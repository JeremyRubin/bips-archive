import P2MRCompression.CSourceLZ4
import P2MRCompression.LZ4Incremental
import P2MRCompression.LZ4Snapshots
import P2MRCompression.LZ4FullPull

namespace P2MRCompression.CSource.LZ4

open LZ4Window
open LZ4Block (Bytes copyMatch copyMatch_length)
open LZ4Block.Incremental (Phase advance stage iteration Pulls finish stage_valid stage_growth)

private abbrev Logical := LZ4Block.Incremental.State

theorem copy_match_source :
    cLZ4Function! "copy_match" = r#"static void copy_match(RsLz4Decoder *d, uint32_t dst, uint32_t count) {
    uint8_t *history = d->history;
    uint32_t src = p2mr_lz4_ring_index(d->produced - d->distance, d->capacity);
    if (d->distance == 1) {
        memset(history + dst, history[src], count);
        return;
    }
    while (count)
        {
            uint32_t piece = p2mr_lz4_match_piece(src, count, d->distance, d->capacity);
            memmove(history + dst, history + src, piece);
            dst += piece;
            src = p2mr_lz4_ring_index(src + piece, d->capacity);
            count -= piece;
        }
}"# := rfl

theorem pull_source_eq : pullSource =
    r#"_Bool rs_lz4_pull(RsLz4Decoder *d, uint32_t limit, RsSpan *output) {
    if (!d || !output || !limit || d->phase == RS_LZ4_BAD)
        return 0;
    const uint32_t start = p2mr_lz4_ring_index(d->produced, d->capacity);
    const uint32_t target = d->produced + p2mr_lz4_span_length(start, limit, d->capacity);
    uint32_t write = start;
    while (d->phase != RS_LZ4_DONE)
        {
            if (d->phase == RS_LZ4_TOKEN && !begin_literals(d))
                goto invalid;
            const uint32_t count = p2mr_lz4_span_length(d->produced, d->pending, target);
            if (count) {
                if (d->phase == RS_LZ4_LITERAL) {
                    memcpy(d->history + write, d->input.data + d->cursor, count);
                    d->cursor += count;
                } else {
                    copy_match(d, write, count);
                }
                d->produced += count;
                d->pending -= count;
                write += count;
            }
            if (d->pending)
                break;
            if (d->phase == RS_LZ4_LITERAL) {
                if (!after_literals(d))
                    goto invalid;
            } else {
                d->phase = RS_LZ4_TOKEN;
            }
            if (d->produced == target)
                break;
        }
    *output = (RsSpan){d->history + start, write - start};
    return 1;
  invalid:
    d->phase = RS_LZ4_BAD;
    return 0;
}"# := rfl

private theorem capacity_bound {capacity : UInt32}
    (power : capacity.toNat.isPowerOfTwo) : capacity.toNat ≤ 2^31 := by
  obtain ⟨shift, h⟩ := power
  have less := capacity.toNat_lt
  have bound : shift ≤ 31 := by
    by_cases small : shift ≤ 31
    · exact small
    · have tooLarge : 2^32 ≤ (2 : Nat)^shift := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  rw [h]
  exact Nat.pow_le_pow_right (by decide) bound

/-- The pull target uses exact arithmetic even for the largest admitted
history buffer. It bounds both the requested output and its contiguous span. -/
theorem pull_geometry (produced capacity limit : UInt32)
    (power : capacity.toNat.isPowerOfTwo) (block : produced.toNat ≤ 4000000)
    (positive : 0 < limit.toNat) :
    let start := ringIndex produced capacity
    let span := spanLength start limit capacity
    let target := produced + span
    start.toNat = produced.toNat % capacity.toNat ∧
      start.toNat < capacity.toNat ∧ 0 < span.toNat ∧
      span.toNat ≤ limit.toNat ∧ start.toNat + span.toNat ≤ capacity.toNat ∧
      target.toNat = produced.toNat + span.toNat := by
  obtain ⟨shift, h⟩ := power
  have atStart := ringIndex_exact produced capacity h
  have fit := Nat.mod_lt produced.toNat (show 0 < capacity.toNat by rw [h]; exact Nat.two_pow_pos _)
  rw [← atStart] at fit
  have inside : ringIndex produced capacity ≤ capacity := UInt32.le_iff_toNat_le.mpr (by omega)
  have exactSpan := spanLength_exact (ringIndex produced capacity) limit capacity inside
  have bound := pullTarget_noOverflow produced (ringIndex produced capacity) limit capacity
    inside block (capacity_bound ⟨shift, h⟩)
  refine ⟨atStart, fit, by omega, by omega, by omega, ?_⟩
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt bound]

/-- Once the cursor is at or before the target, a C copy does exactly
the minimum of the pending length and the remaining space. -/
theorem pull_count (produced pending target : UInt32) (before : produced ≤ target) :
    (spanLength produced pending target).toNat =
      min (target.toNat - produced.toNat) pending.toNat := by
  rw [spanLength_exact _ _ _ before, Nat.min_comm]

/-- Bounds for all three uint32_t updates before the next iteration.
Input cursor advancement is separately limited by the literal's suffix. -/
theorem copy_fields (produced pending write count target capacity : UInt32)
    (inPending : count.toNat ≤ pending.toNat)
    (inTarget : produced.toNat + count.toNat ≤ target.toNat)
    (inBuffer : write.toNat + count.toNat ≤ capacity.toNat) :
    (produced + count).toNat = produced.toNat + count.toNat ∧
      (pending - count).toNat = pending.toNat - count.toNat ∧
      (write + count).toNat = write.toNat + count.toNat := by
  have endBound := target.toNat_lt
  have capacityBound := capacity.toNat_lt
  have sub := UInt32.le_iff_toNat_le.mpr inPending
  exact ⟨by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)],
    UInt32.toNat_sub_of_le _ _ sub,
    by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]⟩

/-- At a token, the equality guard is exactly exhaustion of the
remaining sequence allowance. Incrementing a funded counter is exact. -/
theorem sequence_debit (used limit : UInt32) (within : used ≤ limit) :
    (used = limit ↔ (limit - used).toNat = 0) ∧
      (used ≠ limit → (used + 1).toNat = used.toNat + 1 ∧
        (limit - (used + 1)).toNat = (limit - used).toNat - 1) := by
  have left := UInt32.toNat_sub_of_le _ _ within
  have le := UInt32.le_iff_toNat_le.mp within
  constructor
  · rw [← UInt32.toNat_inj, left]
    omega
  · intro active
    have lt : used.toNat < limit.toNat := by
      have diseq : used.toNat ≠ limit.toNat := fun h => active (UInt32.toNat_inj.mp h)
      omega
    have bound := limit.toNat_lt
    have next : (used + 1).toNat = used.toNat + 1 := by
      rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have live : used + 1 ≤ limit := UInt32.le_iff_toNat_le.mpr (by omega)
    exact ⟨next, by rw [UInt32.toNat_sub_of_le _ _ live, left, next]; omega⟩

theorem first_sequence {s : Logical} {total code pending : Nat} {first : Bool}
    (used limit : UInt32) (within : used ≤ limit)
    (fuel : s.fuel = (limit - used).toNat) (counts : s.Counts limit.toNat)
    (phase : s.phase = .literals pending total code first) :
    first = decide (used ≤ 1) := by
  have seq : s.fuel < limit.toNat ∧ first = decide (s.fuel + 1 = limit.toNat) := by
    simpa only [phase] using counts.2
  have left := UInt32.toNat_sub_of_le _ _ within
  have bound := UInt32.le_iff_toNat_le.mp within
  have usedBefore := seq.1
  rw [fuel, left] at usedBefore
  have sum := Nat.sub_add_cancel bound
  have guard : s.fuel + 1 = limit.toNat ↔ used ≤ 1 := by
    simp only [UInt32.le_iff_toNat_le, UInt32.reduceToNat, fuel, left]
    omega
  simp [seq.2, guard]

/-- A suffix of a backed input span has an exact size_t cursor. A copy
bounded by the suffix is also bounded by the original input object. -/
theorem input_cursor {wire source : Bytes} (suffix : source <:+ wire) :
    wire.drop (wire.length - source.length) = source ∧
      ∀ n ≤ source.length, wire.length - source.length + n ≤ wire.length := by
  obtain ⟨prefixBytes, rfl⟩ := suffix
  simp only [List.length_append, Nat.add_sub_cancel]
  exact ⟨List.drop_left, fun n hn => by omega⟩

/-- The returned span is contiguous and lies within the part of history
written during this pull. It can be read before the next pull overwrites it. -/
theorem borrow_output {cap start : Nat} {s t : Logical} {memory : Ring.Memory}
    (startIndex : start = s.history.length % cap)
    (grew : s.history.length ≤ t.history.length)
    (contiguous : start + (t.history.length - s.history.length) ≤ cap)
    (live : Ring.Represents cap t.history.reverse memory)
    (j : Nat) (inside : j < t.history.length - s.history.length) :
    memory (start + j) = t.history.reverse[s.history.length + j]? := by
  rw [startIndex, ← Ring.contiguous (by omega : s.history.length % cap + j < cap)]
  exact live _ (by simpa only [List.length_reverse] using (show s.history.length + j < t.history.length by omega))
    (by simp only [List.length_reverse]; omega)

/-- Effects of the three C copy paths on backed, disjoint input and
history objects. The byte lists and memory function are the contents of
those objects, while the current output prefix is a ghost observation. -/
inductive Copies (capacity : Nat) (s : Logical) (memory : Ring.Memory) :
    Nat → Bytes → Ring.Memory → Prop where
  | skip : Copies capacity s memory 0 s.history memory
  | literal {count total code : Nat} {first : Bool} (n : Nat)
      (phase : s.phase = .literals count total code first)
      (inputRoom : n ≤ s.source.length)
      (dstRoom : s.history.length % capacity + n ≤ capacity) :
      Copies capacity s memory n ((s.source.take n).reverse ++ s.history)
        (Ring.write (s.history.length % capacity) (s.source.take n) memory)
  | fill {count : Nat} {byte : UInt8} {tail : Bytes} (n : Nat)
      (phase : s.phase = .match count 1) (history : s.history = byte :: tail)
      (read : memory ((s.history.length - 1) % capacity) = some byte)
      (dstRoom : s.history.length % capacity + n ≤ capacity) :
      Copies capacity s memory n (List.replicate n byte ++ byte :: tail)
        (Ring.write (s.history.length % capacity) (List.replicate n byte) memory)
  | match {count distance n : Nat} {out : Bytes} {next : Ring.Memory}
      (phase : s.phase = .match count distance) (general : distance ≠ 1)
      (dstRoom : s.history.length % capacity + n ≤ capacity)
      (steps : Ring.Moves capacity distance n s.history memory out next) :
      Copies capacity s memory n out next

private theorem copyExists (capacity n : Nat) (s : Logical) (memory : Ring.Memory)
    (live : Ring.Represents capacity s.history.reverse memory)
    (supported : 16384 ≤ capacity) (fit : s.history.length % capacity + n ≤ capacity)
    (pending : n ≤ s.phase.pending) (size : Nat) (valid : s.Valid size) :
    ∃ output next, Copies capacity s memory n output next ∧
      Ring.Represents capacity output.reverse next ∧
      (match s.phase with
       | .match _ distance => copyMatch distance n s.history = some output
       | _ => output = (s.source.take n).reverse ++ s.history) := by
  by_cases empty : n = 0
  · subst n
    exact ⟨_, _, .skip, live, by cases h : s.phase <;> simp [copyMatch]⟩
  · cases phase : s.phase with
    | done | token =>
      simp [phase, Phase.pending] at pending
      contradiction
    | literals count total code first =>
      have inputRoom : n ≤ s.source.length := by
        simp [phase, Phase.pending] at pending
        simp [LZ4Block.Incremental.State.Valid, phase] at valid
        omega
      refine ⟨_, _, .literal n phase inputRoom fit, ?_, rfl⟩
      rw [List.reverse_append, List.reverse_reverse]
      simpa using Ring.write_represents (bytes := s.source.take n) live
        (by simpa [Nat.min_eq_left inputRoom] using fit)
    | «match» count distance =>
      have bounds : count ≤ s.room ∧ 0 < distance ∧ distance ≤ 16384 ∧ distance ≤ s.history.length := by
        simpa [phase] using valid.2
      have dist := bounds.2
      by_cases unit : distance = 1
      · subst distance
        cases history : s.history with
        | nil => rw [history] at dist; simp at dist
        | cons byte tail =>
          rw [history] at live fit
          obtain ⟨read, copied, keep⟩ := Ring.fill_piece live (by omega) fit
          refine ⟨_, _, .fill n phase history (by simpa [history] using read)
            (by simpa [history] using fit), ?_, by simpa [phase, history] using copied⟩
          simpa [history] using keep
      · obtain ⟨output, next, trace, keep⟩ := Ring.move_loop capacity distance n s.history
          memory live dist.1 dist.2.2 (by omega) fit
        exact ⟨output, next, .match phase unit fit trace, keep, by simpa [phase] using trace.copy_eq⟩

private theorem copyStage (capacity space : Nat) (s : Logical) (memory : Ring.Memory)
    (live : Ring.Represents capacity s.history.reverse memory)
    (supported : 16384 ≤ capacity) (fit : s.history.length % capacity + space ≤ capacity)
    (size : Nat) (valid : s.Valid size) :
    ∃ t next, stage (s.phase.pending > 0) space s = some t ∧
      Copies capacity s memory (min space s.phase.pending) t.history next ∧
      Ring.Represents capacity t.history.reverse next := by
  let n := min space s.phase.pending
  have fit' : s.history.length % capacity + n ≤ capacity :=
    Nat.le_trans (Nat.add_le_add_left (Nat.min_le_left _ _) _) fit
  obtain ⟨bytes, next, trace, keep, eq⟩ :=
    copyExists capacity n s memory live supported fit' (Nat.min_le_right _ _) size valid
  cases phase : s.phase with
  | done | token =>
    exact ⟨s, memory, by simp [stage, Phase.pending],
      by simpa [phase, Phase.pending] using Copies.skip (capacity := capacity) (s := s) (memory := memory),
      live⟩
  | literals pending total code first =>
    cases pending with
    | zero =>
      exact ⟨s, memory, by simp [stage, Phase.pending],
        by simpa [phase, Phase.pending] using Copies.skip (capacity := capacity) (s := s) (memory := memory),
        live⟩
    | succ pending =>
      have nEq : n = min space (pending + 1) := by simp [n, phase, Phase.pending]
      have bytesEq : bytes = (s.source.take n).reverse ++ s.history := by simpa [phase] using eq
      let t : Logical := ⟨s.source.drop n, s.room - n, bytes, s.fuel,
        .literals (pending + 1 - n) total code first⟩
      refine ⟨t, next, ?_, by simpa only [t, nEq, Phase.pending] using trace, keep⟩
      simp [phase, advance, stage, Phase.pending, t, bytesEq, nEq]
  | «match» pending distance =>
    cases pending with
    | zero =>
      exact ⟨s, memory, by simp [stage, Phase.pending],
        by simpa [phase, Phase.pending] using Copies.skip (capacity := capacity) (s := s) (memory := memory),
        live⟩
    | succ pending =>
      have copied : copyMatch distance (min space (pending + 1)) s.history = some bytes := by
        simpa [phase, n, Phase.pending] using eq
      have nEq : n = min space (pending + 1) := by simp [n, phase, Phase.pending]
      let t : Logical := ⟨s.source, s.room - n, bytes, s.fuel, .match (pending + 1 - n) distance⟩
      exact ⟨t, next, by simp [phase, advance, stage, Phase.pending, copied, Option.bind, t, nEq],
        by simpa only [t, nEq, Phase.pending] using trace, keep⟩

private theorem administrative_history {s t : Logical} {enabled : Bool}
    (ok : stage enabled 0 s = some t) : t.history = s.history := by
  cases enabled
  · cases ok; rfl
  cases phase : s.phase with
  | done =>
    simp [stage, advance, phase] at ok
    subst t
    rfl
  | token first =>
    cases fuel : s.fuel with
    | zero => simp [stage, advance, phase, fuel] at ok
    | succ fuel =>
      cases header : LZ4Block.openLiterals s.source s.room with
      | none => simp [stage, advance, phase, fuel, header, Option.bind] at ok
      | some l =>
        simp [stage, advance, phase, fuel, header, Option.bind] at ok
        subst t
        rfl
  | literals n total code first =>
    cases n with
    | zero =>
      cases header : LZ4Block.closeLiterals s.source s.room s.history.length total code first with
      | none => simp [stage, advance, phase, header, Option.bind] at ok
      | some l =>
        cases l <;> simp [stage, advance, phase, header, Option.bind] at ok <;> subst t <;> rfl
    | succ n =>
      simp [stage, advance, phase] at ok
      subst t
      rfl
  | «match» n distance =>
    cases n <;> simp [stage, advance, phase, copyMatch, Option.bind] at ok <;> subst t <;> rfl

/-- Use the C parser's word arithmetic at the prepared token. The
remaining sequence allowance is the view of the two native counters. -/
def prepareToken (s : Logical) : Option Logical := do
  match s.phase with
  | .token first =>
    match s.fuel with
    | 0 => none
    | fuel + 1 =>
      let lits ← beginLiterals s.source s.room.toUInt32
      some ⟨lits.source, s.room, s.history, fuel,
        .literals lits.count lits.count lits.matchCode first⟩
  | _ => some s

theorem prepareToken_eq (s : Logical) (bound : s.room ≤ 4000000) :
    prepareToken s = stage s.phase.isToken 0 s := by
  cases phase : s.phase with
  | token first =>
    have exactRoom : s.room.toUInt32.toNat = s.room :=
      UInt32.toNat_ofNat_of_lt' (by change s.room < 2^32; omega)
    have read := beginLiterals_eq s.source s.room.toUInt32 (by simpa [exactRoom] using bound)
    cases fuel : s.fuel <;> simp [prepareToken, phase, stage, Phase.isToken, advance, fuel, read, exactRoom]
  | literals | «match» | done => simp [prepareToken, phase, stage, Phase.isToken]

/-- The imported trailer uses the sequence count only to distinguish
the first sequence. The view uses a representative of each case. -/
def closeCopy (s : Logical) : Option Logical := do
  match s.phase with
  | .literals 0 total code first =>
    let sequences : UInt32 := if first then 1 else 2
    let out ← afterLiterals s.source s.room.toUInt32 s.history.length.toUInt32
      total.toUInt32 code.toUInt32 sequences
    match out with
    | .done => some {s with phase := .done}
    | .match rest distance count => some {s with source := rest, phase := .match count distance}
  | .match 0 _ => some {s with phase := .token false}
  | _ => some s

theorem closeCopy_eq (s : Logical) (size : Nat) (valid : s.Valid size) (bounded : size ≤ 4000000) :
    closeCopy s = stage s.phase.canClose 0 s := by
  cases phase : s.phase with
  | literals n total code first =>
    cases n with
    | zero =>
      have fields : 0 ≤ s.room ∧ 0 ≤ s.source.length ∧ 0 ≤ total ∧ total ≤ size ∧ code ≤ 15 := by
        simpa only [phase] using valid.2
      have sizeEq := valid.1
      have room : s.room.toUInt32.toNat = s.room :=
        UInt32.toNat_ofNat_of_lt' (by change s.room < 2^32; omega)
      have pos : s.history.length.toUInt32.toNat = s.history.length :=
        UInt32.toNat_ofNat_of_lt' (by change s.history.length < 2^32; omega)
      have totalEq : total.toUInt32.toNat = total :=
        UInt32.toNat_ofNat_of_lt' (by change total < 2^32; omega)
      have nibble : code.toUInt32.toNat = code :=
        UInt32.toNat_ofNat_of_lt' (by change code < 2^32; omega)
      have left : s.room.toUInt32.toNat ≤ 4000000 := by omega
      have small : code.toUInt32.toNat ≤ 15 := by omega
      cases first <;>
        simp [closeCopy, phase, stage, Phase.canClose, advance, afterLiterals_eq _ _ _ _ _ _ left small,
          room, pos, totalEq, nibble] <;> rfl
    | succ n => simp [closeCopy, phase, stage, Phase.canClose]
  | «match» n distance =>
    cases n <;> simp [closeCopy, phase, stage, Phase.canClose, advance]
  | token | done => simp [closeCopy, phase, stage, Phase.canClose]

/-- A source loop iteration has only two rejecting parser calls. If the
first succeeds, all copies are defined before trying the second. -/
inductive Iterates (cap space : Nat) (s : Logical) (memory : Ring.Memory) :
    Option Logical → Ring.Memory → Prop where
  | badToken (bound : s.room ≤ 4000000) (rejected : prepareToken s = none) :
      Iterates cap space s memory none memory
  | copy {size : Nat} {p q : Logical} {out : Option Logical} {next : Ring.Memory}
      (bound : size ≤ 4000000) (valid : s.Valid size)
      (pre : prepareToken s = some p)
      (ran : stage (p.phase.pending > 0) space p = some q)
      (writes : Copies cap p memory (min space p.phase.pending) q.history next)
      (breaks : q.phase.pending > 0 → q.history.length = s.history.length + space)
      (after : closeCopy q = out) :
      Iterates cap space s memory out next

theorem iteration_realized {cap space size : Nat} {s : Logical} {memory : Ring.Memory}
    (valid : s.Valid size) (bounded : size ≤ 4000000)
    (live : Ring.Represents cap s.history.reverse memory)
    (supported : 16384 ≤ cap) (fit : s.history.length % cap + space ≤ cap) :
    ∃ next, Iterates cap space s memory (iteration space s) next ∧
      ∀ t, iteration space s = some t → Ring.Represents cap t.history.reverse next := by
  have roomBound : s.room ≤ 4000000 := by have := valid.1; omega
  have cPre := prepareToken_eq s roomBound
  cases pre : stage s.phase.isToken 0 s with
  | none =>
    rw [show iteration space s = none by simp [iteration, pre]]
    exact ⟨_, .badToken roomBound (cPre.trans pre), by simp⟩
  | some p =>
    have same := administrative_history pre
    have pValid := stage_valid valid pre
    obtain ⟨q, next, copied, trace, keep⟩ :=
      copyStage cap space p memory (by simpa [same] using live) supported
        (by simpa [same] using fit) size pValid
    have result : iteration space s = stage q.phase.canClose 0 q := by
      simp [iteration, pre, copied]
    have cAfter := closeCopy_eq q size (stage_valid pValid copied) bounded
    have breaks (left : q.phase.pending > 0) : q.history.length = s.history.length + space := by
      rw [← same]
      exact LZ4Block.Incremental.pending_fills_span pValid copied left
    refine ⟨next,
      .copy bounded valid (cPre.trans pre) copied trace breaks (cAfter.trans result.symm), fun t ok => ?_⟩
    rw [result] at ok
    simpa [← administrative_history ok] using keep

/-- Finite operational trace of the source loop. The only unsuccessful
return marks the decoder bad. Successful returns expose a borrowed view
of the final memory as specified by `borrow_output`. -/
inductive Calls (cap target : Nat) : Logical → Ring.Memory → Option (Logical × Ring.Memory) → Prop where
  | stop {s : Logical} {memory : Ring.Memory}
      (finished : s.phase = .done ∨ target ≤ s.history.length) :
      Calls cap target s memory (some (s, memory))
  | reject {s : Logical} {memory next : Ring.Memory}
      (active : s.phase ≠ .done) (room : s.history.length < target)
      (ran : Iterates cap (target - s.history.length) s memory none next) :
      Calls cap target s memory none
  | more {s t : Logical} {memory next : Ring.Memory} {out : Option (Logical × Ring.Memory)}
      (active : s.phase ≠ .done) (room : s.history.length < target)
      (ran : Iterates cap (target - s.history.length) s memory (some t) next)
      (rest : Calls cap target t next out) :
      Calls cap target s memory out

theorem Iterates.eq_iteration {cap space : Nat} {s : Logical} {memory next : Ring.Memory}
    {out : Option Logical} (ran : Iterates cap space s memory out next) :
    iteration space s = out := by
  cases ran with
  | badToken bound pre => simp [iteration, ← prepareToken_eq s bound, pre]
  | @copy size p q _ _ bound valid pre copied _ _ after =>
    have roomBound : s.room ≤ 4000000 := by have := valid.1; omega
    have prep := (prepareToken_eq s roomBound).symm.trans pre
    have qValid := stage_valid (stage_valid valid prep) copied
    simp [iteration, prep, copied, ← closeCopy_eq q size qValid bound, after]

theorem Calls.projects {cap target : Nat} {s : Logical} {memory : Ring.Memory}
    {out : Option (Logical × Ring.Memory)} (ran : Calls cap target s memory out) :
    Pulls target s (out.map Prod.fst) := by
  induction ran with
  | stop finished => exact .stop finished
  | reject active room ran => exact .reject active room ran.eq_iteration
  | more active room ran _ ih => exact .more active room ran.eq_iteration ih

theorem Calls.cursor_counts {cap target limit : Nat} {s t : Logical} {memory final : Ring.Memory}
    {out : Option (Logical × Ring.Memory)} (ran : Calls cap target s memory out)
    (ok : out = some (t, final)) (counts : s.Counts limit) :
    t.source <:+ s.source ∧ t.Counts limit := by
  induction ran with
  | stop => cases ok; exact ⟨List.suffix_rfl, counts⟩
  | reject => contradiction
  | more _ _ ran _ ih =>
    have eq := ran.eq_iteration
    obtain ⟨suffix, counted⟩ := ih ok (LZ4Block.Incremental.iteration_counts counts eq)
    exact ⟨suffix.trans (LZ4Block.Incremental.iteration_suffix eq), counted⟩

private theorem spanFits {cap target : Nat} {before after : Logical}
    (positive : 0 < cap)
    (grew : before.history.length ≤ after.history.length)
    (fit : before.history.length % cap + (target - before.history.length) ≤ cap)
    (within : after.history.length ≤ target) :
    after.history.length % cap + (target - after.history.length) ≤ cap := by
  by_cases atTarget : target = after.history.length
  · simp [atTarget, Nat.le_of_lt (Nat.mod_lt _ positive)]
  · have address : after.history.length % cap =
        before.history.length % cap + (after.history.length - before.history.length) := by
      have eq : before.history.length + (after.history.length - before.history.length) =
          after.history.length := by omega
      conv => lhs; rw [← eq]
      exact Ring.contiguous (by omega)
    omega

theorem pull_realized {cap target size : Nat} {s : Logical} {out : Option Logical}
    (run : Pulls target s out) (valid : s.Valid size) (bounded : size ≤ 4000000)
    (supported : 16384 ≤ cap) (memory : Ring.Memory)
    (live : Ring.Represents cap s.history.reverse memory)
    (fit : s.history.length % cap + (target - s.history.length) ≤ cap) :
    ∃ result, Calls cap target s memory result ∧ result.map Prod.fst = out ∧
      ∀ t next, result = some (t, next) → Ring.Represents cap t.history.reverse next := by
  induction run generalizing memory with
  | stop finished =>
    exact ⟨some (_, _), .stop finished, rfl, fun _ _ eq => by cases eq; exact live⟩
  | reject active room failed =>
    obtain ⟨next, ran, _⟩ := iteration_realized valid bounded live supported fit
    rw [failed] at ran
    exact ⟨none, .reject active room ran, rfl, by simp⟩
  | @more s t out active room advanced _ ih =>
    obtain ⟨next, ran, writes⟩ := iteration_realized valid bounded live supported fit
    rw [advanced] at ran
    have grew := LZ4Block.Incremental.iteration_growth valid advanced
    have nextFit := spanFits (by omega) grew.1 fit (by omega)
    obtain ⟨result, rest, projected, keep⟩ :=
      ih (LZ4Block.Incremental.iteration_valid valid advanced) next (writes t advanced) nextFit
    exact ⟨result, .more active room ran rest, projected, keep⟩

private theorem Copies.suffix {cap n : Nat} {s : Logical} {memory next : Ring.Memory} {out : Bytes}
    (ran : Copies cap s memory n out next) : s.history <:+ out := by
  cases ran with
  | skip => exact List.suffix_rfl
  | literal => exact List.suffix_append _ _
  | fill _ _ history _ _ => rw [history]; exact List.suffix_append _ _
  | «match» _ _ _ trace => exact LZ4Block.copyMatch_suffix trace.copy_eq

private theorem Iterates.suffix {cap space : Nat} {s t : Logical} {memory next : Ring.Memory}
    {out : Option Logical} (ran : Iterates cap space s memory out next) (ok : out = some t) :
    s.history <:+ t.history := by
  cases ran with
  | badToken => contradiction
  | @copy size p q _ _ bound valid pre copied trace _ after =>
    have roomBound : s.room ≤ 4000000 := by have := valid.1; omega
    have prep := (prepareToken_eq s roomBound).symm.trans pre
    have qValid := stage_valid (stage_valid valid prep) copied
    have before := administrative_history prep
    have after := administrative_history ((closeCopy_eq q size qValid bound).symm.trans (after.trans ok))
    rw [after, ← before]
    exact trace.suffix

theorem Calls.prefix {cap target : Nat} {s t : Logical} {memory final : Ring.Memory}
    {out : Option (Logical × Ring.Memory)} (ran : Calls cap target s memory out)
    (ok : out = some (t, final)) : s.history.reverse <+: t.history.reverse := by
  induction ran with
  | stop => cases ok; exact List.prefix_rfl
  | reject => contradiction
  | more _ _ ran _ ih => exact (ran.suffix rfl).reverse.trans (ih ok)

private theorem Calls.progress {cap size target : Nat} {s t : Logical} {memory final : Ring.Memory}
    {out : Option (Logical × Ring.Memory)} (ran : Calls cap target s memory out)
    (ok : out = some (t, final)) (valid : s.Valid size) :
    t.rank ≤ s.rank ∧ (s.phase ≠ .done → s.history.length < target → t.rank < s.rank) := by
  induction ran with
  | stop finished =>
    cases ok
    exact ⟨Nat.le_refl _, fun live fit => False.elim
      (finished.elim live (fun h => (Nat.not_le_of_gt fit) h))⟩
  | reject => contradiction
  | more active room ran _ ih =>
    have eq := ran.eq_iteration
    have drop := LZ4Block.Incremental.iteration_rank valid active (by omega) eq
    have rest := (ih ok (LZ4Block.Incremental.iteration_valid valid eq)).1
    exact ⟨by omega, fun _ _ => by omega⟩

private def target (cap : Nat) (limit : UInt32) (s : Logical) : Nat :=
  s.history.length + min limit.toNat (cap - s.history.length % cap)

theorem target_eq (capacity produced limit : UInt32) (s : Logical)
    (position : produced.toNat = s.history.length) (bounded : produced.toNat ≤ 4000000)
    (power : capacity.toNat.isPowerOfTwo) (positive : 0 < limit.toNat) :
    let start := ringIndex produced capacity
    (produced + spanLength start limit capacity).toNat = target capacity.toNat limit s := by
  dsimp
  obtain ⟨atStart, fit, _, _, _, exactTarget⟩ := pull_geometry produced capacity limit power bounded positive
  have inside := UInt32.le_iff_toNat_le.mpr (Nat.le_of_lt fit)
  rw [exactTarget, spanLength_exact _ _ _ inside, atStart, position]
  rfl

/-- Completed calls with their borrowed spans consumed before the next
call. The caller supplies any positive limit for each suspension. -/
inductive BlockCalls (cap : Nat) (limit : Logical → UInt32) :
    Logical → Ring.Memory → Option Bytes → Prop where
  | done {s : Logical} {memory : Ring.Memory} (finished : s.phase = .done) :
      BlockCalls cap limit s memory (some [])
  | reject {s : Logical} {memory : Ring.Memory}
      (ran : Calls cap (target cap (limit s) s) s memory none) :
      BlockCalls cap limit s memory none
  | more {s t : Logical} {memory final : Ring.Memory} {out : Option Bytes} {part : Bytes}
      (ran : Calls cap (target cap (limit s) s) s memory (some (t, final)))
      (checkedSize : part.length = t.history.length - s.history.length)
      (read : ∀ j < part.length, final (s.history.length % cap + j) = part[j]?)
      (partEq : part = t.history.reverse.drop s.history.length)
      (rest : BlockCalls cap limit t final out) :
      BlockCalls cap limit s memory (out.map (part ++ ·))

theorem BlockCalls.eq_finish {cap : Nat} {limit : Logical → UInt32}
    {s : Logical} {memory : Ring.Memory} {out : Option Bytes}
    (run : BlockCalls cap limit s memory out) :
    out.map (s.history.reverse ++ ·) = (finish s).map List.reverse := by
  induction run with
  | done done => simp [finish, done]
  | reject ran =>
    have eq := ran.projects.eq_finish
    simpa using congrArg (Option.map List.reverse) eq
  | @more s t memory final out part ran _ _ partEq _ ih =>
    have reference : finish t = finish s := ran.projects.eq_finish
    have whole : s.history.reverse ++ part = t.history.reverse := by
      obtain ⟨tail, eq⟩ := ran.prefix rfl
      rw [partEq, ← eq, ← List.length_reverse (as := s.history), List.drop_left]
    rw [← reference, ← ih, Option.map_map]
    simp only [Function.comp_def, ← List.append_assoc, whole]

theorem block_calls (cap size : Nat) (limit : Logical → UInt32)
    (supported : 16384 ≤ cap) (bounded : size ≤ 4000000) (positive : ∀ s, 0 < (limit s).toNat)
    (s : Logical) (memory : Ring.Memory) (valid : s.Valid size)
    (live : Ring.Represents cap s.history.reverse memory) :
    ∃ out, BlockCalls cap limit s memory out := by
  if done : s.phase = .done then exact ⟨_, .done done⟩ else
    let endPos := target cap (limit s) s
    have capPos : 0 < cap := by omega
    have startInside := Nat.mod_lt s.history.length capPos
    have startLt : s.history.length < endPos := by
      have funded := positive s
      dsimp [endPos, target]
      omega
    have fits : s.history.length % cap + (endPos - s.history.length) ≤ cap := by
      dsimp [endPos, target]
      omega
    obtain ⟨output, trace⟩ := LZ4Block.Incremental.pulls endPos size s valid
    obtain ⟨result, ran, eq, keep⟩ := pull_realized trace valid bounded supported memory live fits
    cases result with
    | none => exact ⟨none, .reject ran⟩
    | some entry =>
      obtain ⟨t, final⟩ := entry
      have projected : Pulls endPos s (some t) := ran.projects
      obtain ⟨tValid, grew, atMost, _⟩ := projected.bounds rfl valid (by omega)
      have less := (ran.progress rfl valid).2 done startLt
      have liveNext := keep t final rfl
      obtain ⟨out, rest⟩ := block_calls cap size limit supported bounded positive t final tValid liveNext
      let part := t.history.reverse.drop s.history.length
      have partSize : part.length = t.history.length - s.history.length := by simp [part]
      have read (j : Nat) (inside : j < part.length) :
          final (s.history.length % cap + j) = part[j]? := by
        rw [List.getElem?_drop]
        exact borrow_output rfl grew (by omega) liveNext j (by omega)
      exact ⟨_, .more ran partSize read rfl rest⟩
termination_by s.rank

/-- On backed buffers admitted by begin, every schedule of positive pull
limits has a finite source trace. Its observed output, or rejection,
is exactly the total block decoder result for the same wire bytes. -/
theorem decode_refines (a : BeginArgs) (wire : Bytes)
    (admitted : (begin {a with inputLength := wire.length}).1 = true)
    (limit : Logical → UInt32) (positive : ∀ s, 0 < (limit s).toNat)
    (memory : Ring.Memory) :
    ∃ out, BlockCalls a.capacity.toNat limit
        (LZ4Block.Incremental.start wire a.size.toNat a.sequenceLimit.toNat) memory out ∧
      out = LZ4Block.decode wire a.size.toNat a.sequenceLimit.toNat := by
  obtain ⟨supported, bounded⟩ := begin_success_bounds _ admitted
  let s := LZ4Block.Incremental.start wire a.size.toNat a.sequenceLimit.toNat
  have live : Ring.Represents a.capacity.toNat s.history.reverse memory := by
    simp [s, LZ4Block.Incremental.start, Ring.Represents]
  obtain ⟨out, ran⟩ := block_calls a.capacity.toNat a.size.toNat limit supported bounded positive s memory
    (LZ4Block.Incremental.start_valid ..) live
  refine ⟨out, ran, ?_⟩
  have eq := ran.eq_finish
  rw [LZ4Block.Incremental.start_eq wire a.size.toNat a.sequenceLimit.toNat bounded] at eq
  simpa [s, LZ4Block.Incremental.start] using eq

/-- A frame refill requests the whole block in one call. Every successful
return is in DONE, fills the cache prefix, and has a funded sequence count. -/
theorem full_pull_refines (a : BeginArgs) (wire : Bytes)
    (admitted : (begin {a with inputLength := wire.length}).1 = true)
    (positive : 0 < a.size.toNat) (fits : a.size.toNat ≤ a.capacity.toNat)
    (memory : Ring.Memory) :
    let s := LZ4Block.Incremental.start wire a.size.toNat a.sequenceLimit.toNat
    ∃ result, Calls a.capacity.toNat a.size.toNat s memory result ∧
      result.map (fun p => p.1.history.reverse) =
        LZ4Block.decode wire a.size.toNat a.sequenceLimit.toNat ∧
      ∀ t final, result = some (t, final) →
        t.phase = .done ∧ t.history.length = a.size.toNat ∧ t.Counts a.sequenceLimit.toNat ∧
          ∀ j < a.size.toNat, final j = t.history.reverse[j]? := by
  obtain ⟨supported, bounded⟩ := begin_success_bounds _ admitted
  let s := LZ4Block.Incremental.start wire a.size.toNat a.sequenceLimit.toNat
  have valid : s.Valid a.size.toNat := LZ4Block.Incremental.start_valid ..
  have live : Ring.Represents a.capacity.toNat s.history.reverse memory := by
    simp [s, LZ4Block.Incremental.start, Ring.Represents]
  have span : s.history.length % a.capacity.toNat + (a.size.toNat - s.history.length) ≤
      a.capacity.toNat := by simpa [s, LZ4Block.Incremental.start] using fits
  obtain ⟨out, pulls⟩ := LZ4Block.Incremental.pulls a.size.toNat a.size.toNat s valid
  obtain ⟨result, ran, projected, keeps⟩ :=
    pull_realized pulls valid bounded supported memory live span
  have exactBlock := congrArg (Option.map List.reverse) pulls.eq_finish
  rw [LZ4Block.Incremental.start_eq wire a.size.toNat a.sequenceLimit.toNat bounded] at exactBlock
  cases result with
  | none =>
    have rejected : out = none := projected.symm
    rw [rejected] at exactBlock
    exact ⟨none, ran, exactBlock, fun _ _ h => by contradiction⟩
  | some result =>
    obtain ⟨t, final⟩ := result
    have returned : out = some t := projected.symm
    have done : t.phase = .done :=
      LZ4Block.Incremental.Pulls.full_done positive (returned ▸ pulls)
    have startFits : s.history.length ≤ a.size.toNat := Nat.zero_le _
    have finalValid := (pulls.bounds returned valid startFits).1
    have length := finalValid.1
    have noRoom : t.room = 0 := by simpa only [LZ4Block.Incremental.State.Valid, done] using finalValid.2
    have exactLength : t.history.length = a.size.toNat := by omega
    have counts := (ran.cursor_counts rfl (LZ4Block.Incremental.start_counts ..)).2
    rw [returned] at exactBlock
    simp only [Option.bind_some, finish, done, Option.map_some] at exactBlock
    refine ⟨some (t, final), ran, exactBlock, ?_⟩
    intro t' final' same
    cases same
    refine ⟨done, exactLength, counts, fun j hj => ?_⟩
    have accessible := keeps t final rfl j (by simpa [exactLength] using hj)
      (by simp only [List.length_reverse, exactLength]; omega)
    simpa [Nat.mod_eq_of_lt (show j < a.capacity.toNat by omega)] using accessible

/-- The C pull target from an empty cache is exactly the declared frame
size. This connects the single-call trace to the C limit and ring fields. -/
theorem full_pull_target (capacity size : UInt32) (power : capacity.toNat.isPowerOfTwo)
    (positive : 0 < size.toNat) (fits : size.toNat ≤ capacity.toNat) (wire : Bytes) (fuel : Nat) :
    ((0 : UInt32) + spanLength (ringIndex 0 capacity) size capacity).toNat = size.toNat := by
  let s := LZ4Block.Incremental.start wire size.toNat fuel
  rw [target_eq capacity 0 size s rfl (by decide) power positive]
  simp [target, s, LZ4Block.Incremental.start, Nat.min_eq_left fits]

/-- The decoder also inherits the exact block-model round trip for
every certified encoder plan. The heuristic match search has its own
obligation to produce a certificate of this kind. -/
theorem decode_plan (a : BeginArgs) {bytes : Bytes} {plan : LZ4Block.Plan}
    (admitted : (begin {a with inputLength := (LZ4Block.encode plan).length}).1 = true)
    (valid : LZ4Block.Valid [] bytes.length true plan bytes)
    (size : a.size.toNat = bytes.length) (budget : LZ4Block.sequences plan ≤ a.sequenceLimit.toNat)
    (limit : Logical → UInt32) (positive : ∀ s, 0 < (limit s).toNat) (memory : Ring.Memory) :
    BlockCalls a.capacity.toNat limit
      (LZ4Block.Incremental.start (LZ4Block.encode plan) a.size.toNat a.sequenceLimit.toNat) memory
      (some bytes) := by
  obtain ⟨out, ran, eq⟩ := decode_refines a (LZ4Block.encode plan) admitted limit positive memory
  have bounded := (begin_success_bounds _ admitted).2
  rw [size, LZ4Block.decode_encode valid (size ▸ bounded) budget] at eq
  exact eq ▸ ran

end P2MRCompression.CSource.LZ4
