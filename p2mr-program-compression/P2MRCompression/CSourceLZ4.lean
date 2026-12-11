import P2MRCompression.CSourceFrontend
import P2MRCompression.LZ4Block

namespace P2MRCompression.CSource.LZ4

open LZ4Block (Bytes)

theorem constants_eq :
    (cLZ4EnumValue! "RS_LZ4_WINDOW") = 16384 ∧
    (cLZ4EnumValue! "RS_LZ4_PROGRAM_LIMIT") = 4000000 ∧
    (cLZ4EnumValue! "LZ4_MIN_MATCH") = 4 ∧
    (cLZ4EnumValue! "LZ4_LAST_LITERALS") = 5 ∧
    (cLZ4EnumValue! "LZ4_MATCH_MARGIN") = 12 := by decide +kernel

theorem decoder_type :
    cLZ4Function! "RsLz4Decoder" = r#"struct {
    RsSpan input;
    uint8_t *history;
    uint32_t capacity;
    uint32_t size;
    uint32_t produced;
    uint32_t pending;
    uint32_t literal_size;
    uint32_t distance;
    uint32_t sequences;
    uint32_t sequence_limit;
    size_t cursor;
    uint8_t match_code;
    RsLz4Phase phase;
}"# := rfl

theorem span_type :
    cLZ4Function! "RsSpan" = r#"struct {
    const uint8_t *data;
    size_t len;
}"# := rfl

theorem phase_type :
    cLZ4Function! "RsLz4Phase" = r#"enum {
    RS_LZ4_TOKEN,
    RS_LZ4_LITERAL,
    RS_LZ4_MATCH,
    RS_LZ4_DONE,
    RS_LZ4_BAD
}"# := rfl

/-- The control phases stored by the native incremental decoder. -/
inductive Phase where
  | token | literal | match | done | bad
  deriving DecidableEq, Repr

/-- C-width state after `rs_lz4_begin`; pointer validity is carried by the
refinement relation rather than represented as an address in the model. -/
structure State where
  capacity : UInt32
  size : UInt32
  sequenceLimit : UInt32
  phase : Phase
  deriving DecidableEq, Repr

structure BeginArgs where
  decoderPresent : Bool
  inputPresent : Bool
  inputLength : Nat
  historyPresent : Bool
  capacity : UInt32
  size : UInt32
  sequenceLimit : UInt32

private def renderBegin := r#"_Bool rs_lz4_begin(RsLz4Decoder *d, RsSpan input, uint32_t size, uint8_t *history, uint32_t capacity, uint32_t sequence_limit) {
    if (!d)
        return 0;
    *d = (RsLz4Decoder){.phase = RS_LZ4_BAD};
    if (!input.data || !input.len || !history || capacity < RS_LZ4_WINDOW || (capacity & (capacity - 1)) || size > RS_LZ4_PROGRAM_LIMIT)
        return 0;
    *d = (RsLz4Decoder){.input = input, .history = history, .capacity = capacity, .size = size, .sequence_limit = sequence_limit, .phase = RS_LZ4_TOKEN};
    return 1;
}"#

/-- Pin the refinement proof to the definition in the compiled codec. -/
def beginSource : String := cLZ4Function! "rs_lz4_begin"
def pullSource : String := cLZ4Function! "rs_lz4_pull"

theorem begin_source_eq : beginSource = renderBegin := rfl

private def powerOfTwoCapacity (capacity : UInt32) : Bool :=
  capacity &&& (capacity - 1) == 0

/-- Operational meaning of the imported initialization body. A present
decoder is left in the sticky bad phase on every rejected argument set. -/
def begin (a : BeginArgs) : Bool × Option State :=
  if !a.decoderPresent then (false, none)
  else if !a.inputPresent || a.inputLength = 0 || !a.historyPresent ||
      a.capacity < 16384 || !powerOfTwoCapacity a.capacity || a.size > 4000000 then
    (false, some ⟨0, 0, 0, .bad⟩)
  else
    (true, some ⟨a.capacity, a.size, a.sequenceLimit, .token⟩)

theorem begin_success_iff (a : BeginArgs) :
    (begin a).1 = true ↔
      a.decoderPresent = true ∧ a.inputPresent = true ∧ a.inputLength ≠ 0 ∧
      a.historyPresent = true ∧ ¬ a.capacity < 16384 ∧
      powerOfTwoCapacity a.capacity = true ∧ ¬ a.size > 4000000 := by
  cases hd : a.decoderPresent <;> cases hi : a.inputPresent <;>
    cases hh : a.historyPresent <;> cases hp : powerOfTwoCapacity a.capacity <;>
    by_cases hl : a.inputLength = 0 <;> by_cases hc : a.capacity < 16384 <;>
    by_cases hs : a.size > 4000000 <;>
    simp [begin, hd, hi, hh, hp, hl, hc, hs]

theorem begin_success_bounds (a : BeginArgs) (ok : (begin a).1 = true) :
    16384 ≤ a.capacity.toNat ∧ a.size.toNat ≤ 4000000 := by
  obtain ⟨_, _, _, _, capacity, _, size⟩ := (begin_success_iff a).mp ok
  simp only [UInt32.lt_iff_toNat_lt, UInt32.reduceToNat] at capacity size
  omega

theorem begin_capacity (a : BeginArgs) (ok : (begin a).1 = true) :
    a.capacity.toNat.isPowerOfTwo := by
  have enough := (begin_success_bounds a ok).1
  have one : (1 : UInt32) ≤ a.capacity := by
    simp only [UInt32.le_iff_toNat_le, UInt32.reduceToNat]
    omega
  have mask := ((begin_success_iff a).mp ok).2.2.2.2.2.1
  simp only [powerOfTwoCapacity, beq_iff_eq] at mask
  have eq := congrArg UInt32.toNat mask
  simp only [UInt32.toNat_and, UInt32.toNat_sub_of_le _ _ one, UInt32.reduceToNat] at eq
  exact (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (by omega)).mp eq

theorem begin_success_state (a : BeginArgs) (ok : (begin a).1 = true) :
    (begin a).2 = some ⟨a.capacity, a.size, a.sequenceLimit, .token⟩ := by
  obtain ⟨hd, hi, hl, hh, hc, hp, hs⟩ := (begin_success_iff a).mp ok
  simp [begin, hd, hi, hl, hh, hc, hp, hs]

theorem decode_length_source :
    cLZ4Function! "decode_length" = r#"static _Bool decode_length(RsLz4Decoder *d, uint32_t code, uint32_t base, uint32_t room, uint32_t *length) {
    uint32_t len = code + base;
    if (len > room)
        return 0;
    if (code == 15) {
        uint8_t byte;
        do {
            if (d->cursor == d->input.len)
                return 0;
            byte = d->input.data[d->cursor++];
            len = p2mr_lz4_extend(len, byte, room);
            if (len == 4294967295U)
                return 0;
        } while (byte == 255);
    }
    *length = len;
    return 1;
}"# := rfl

/-- The input argument is the suffix at the C cursor. The reload guard
checks for an empty suffix before reading or advancing the cursor. -/
def extendLength (room len : UInt32) : Bytes → Option (UInt32 × Bytes)
  | [] => none
  | byte :: rest =>
    let next := LZ4Window.extend len byte room
    if next = 0xffffffff then none
    else if byte = 255 then extendLength room next rest else some (next, rest)

def decodeLength (code base room : UInt32) (suffix : Bytes) : Option (UInt32 × Bytes) :=
  let len := code + base
  if len > room then none
  else if code = 15 then extendLength room len suffix else some (len, suffix)

private def lengthView (result : Option (UInt32 × Bytes)) : Option (Nat × Bytes) :=
  result.map fun (len, suffix) => (len.toNat, suffix)

private theorem extendLength_eq (room len : UInt32) (suffix : Bytes)
    (bound : room.toNat ≤ 4000000) :
    lengthView (extendLength room len suffix) = LZ4Block.readExtra room.toNat len.toNat suffix := by
  induction suffix generalizing len with
  | nil => rfl
  | cons byte rest ih =>
    have exactLen := LZ4Window.extend_exact len byte room
    have continuation : byte = 255 ↔ byte.toNat = 255 := by
      rw [← UInt8.toNat_inj]
      rfl
    by_cases fits : len.toNat + byte.toNat ≤ room.toNat
    · rw [if_pos fits] at exactLen
      have live : LZ4Window.extend len byte room ≠ 0xffffffff := by
        intro sentinel
        rw [sentinel] at exactLen
        change 4294967295 = _ at exactLen
        omega
      by_cases more : byte.toNat = 255
      · have h : ¬room.toNat < len.toNat + 255 := by omega
        simp [extendLength, live, continuation, more, ih, exactLen, LZ4Block.readExtra, h]
      · simp [extendLength, live, continuation, more, lengthView, exactLen, LZ4Block.readExtra,
          Nat.not_lt.mpr fits]
    · rw [if_neg fits] at exactLen
      have stop : LZ4Window.extend len byte room = 0xffffffff := UInt32.toNat_inj.mp exactLen
      simp [extendLength, stop, lengthView, LZ4Block.readExtra, Nat.lt_of_not_ge fits]

/-- Both native call sites use a four-bit code and base zero or four.
Every byte string, including truncated continuations, agrees with the
reference parser. -/
theorem decodeLength_eq (code base room : UInt32) (suffix : Bytes)
    (bound : room.toNat ≤ 4000000) (small : code.toNat + base.toNat < 2^32) :
    lengthView (decodeLength code base room suffix) =
      LZ4Block.readLength code.toNat base.toNat room.toNat suffix := by
  have sum : (code + base).toNat = code.toNat + base.toNat := by
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt small]
  have extended : code = 15 ↔ code.toNat = 15 := by
    rw [← UInt32.toNat_inj]
    rfl
  simp only [decodeLength, LZ4Block.readLength, UInt32.lt_iff_toNat_lt, sum, extended]
  split
  · rfl
  · split
    · rw [extendLength_eq room (code + base) suffix bound, sum]
    · simp [lengthView, sum]

theorem begin_literals_source :
    cLZ4Function! "begin_literals" = r#"static _Bool begin_literals(RsLz4Decoder *d) {
    if (d->cursor == d->input.len || d->sequences == d->sequence_limit)
        return 0;
    ++d->sequences;
    uint8_t token = d->input.data[d->cursor++];
    d->match_code = (uint8_t)p2mr_lz4_match_code(token);
    if (!decode_length(d, p2mr_lz4_literal_code(token), 0, d->size - d->produced, &d->pending) || d->pending > d->input.len - d->cursor)
        return 0;
    d->literal_size = d->pending;
    d->phase = RS_LZ4_LITERAL;
    return 1;
}"# := rfl

theorem after_literals_source :
    cLZ4Function! "after_literals" = r#"static _Bool after_literals(RsLz4Decoder *d) {
    if (d->cursor == d->input.len) {
        if (d->produced != d->size || (d->sequences > 1 && d->literal_size < LZ4_LAST_LITERALS))
            return 0;
        d->phase = RS_LZ4_DONE;
        return 1;
    }
    const uint32_t room = d->size - d->produced;
    if (d->input.len - d->cursor < 2 || room < LZ4_MATCH_MARGIN)
        return 0;
    const uint8_t *offset = d->input.data + d->cursor;
    d->distance = (uint32_t)offset[0] | (uint32_t)offset[1] << 8;
    d->cursor += 2;
    if (!p2mr_lz4_valid_distance(d->distance, d->produced) || !decode_length(d, d->match_code, LZ4_MIN_MATCH, room - LZ4_LAST_LITERALS, &d->pending))
        return 0;
    d->phase = RS_LZ4_MATCH;
    return 1;
}"# := rfl

/-- Suffix and remaining-room view of the imported token parser. The
sequence guard and advance are handled at the token transition. -/
def beginLiterals (source : Bytes) (room : UInt32) : Option LZ4Block.Literals :=
  match source with
  | [] => none
  | token :: rest => do
    let (count, tail) ← lengthView (decodeLength (LZ4Window.literalCode token) 0 room rest)
    if count > tail.length then none
    else some ⟨count, tail, (LZ4Window.matchCode token).toUInt8.toNat⟩

theorem beginLiterals_eq (source : Bytes) (room : UInt32) (bounded : room.toNat ≤ 4000000) :
    beginLiterals source room = LZ4Block.openLiterals source room.toNat := by
  cases source with
  | nil => rfl
  | cons token rest =>
    have small : (LZ4Window.literalCode token).toNat + (0 : UInt32).toNat < 2^32 := by
      simpa using (LZ4Window.literalCode token).toNat_lt
    have code : (LZ4Window.matchCode token).toUInt8.toNat = (LZ4Window.matchCode token).toNat := by
      simp [LZ4Window.matchCode]
      omega
    simp [beginLiterals, LZ4Block.openLiterals, decodeLength_eq _ _ _ _ bounded small, code]

private def offset (lo hi : UInt8) : UInt32 := lo.toUInt32 ||| (hi.toUInt32 <<< 8)

private theorem offset_eq (lo hi : UInt8) :
    (offset lo hi).toNat = lo.toNat + 256 * hi.toNat := by
  have hhi := hi.toNat_lt
  have shifted : (hi.toUInt32 <<< (8 : UInt32)).toNat = hi.toNat <<< 8 := by
    simp only [UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, UInt32.reduceToNat]
    apply Nat.mod_eq_of_lt
    rw [Nat.shiftLeft_eq]
    change hi.toNat * 256 < 2^32
    omega
  rw [offset, UInt32.toNat_or, UInt8.toNat_toUInt32, shifted, Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt lo.toNat_lt, Nat.shiftLeft_eq]
  omega

/-- The trailer checks apply after all pending literals have been copied. -/
def afterLiterals (source : Bytes) (room produced total code sequences : UInt32) :
    Option LZ4Block.AfterLiterals :=
  match source with
  | [] =>
    if room ≠ 0 || (sequences > 1 && total < 5) then none else some .done
  | lo :: hi :: rest =>
    if room < 12 then none else
    let distance := offset lo hi
    if LZ4Window.validDistance distance produced ≠ 1 then none else do
    let (count, tail) ← lengthView (decodeLength code 4 (room - 5) rest)
    some (.match tail distance.toNat count)
  | [_] => none

theorem afterLiterals_eq (source : Bytes) (room produced total code sequences : UInt32)
    (bounded : room.toNat ≤ 4000000) (nibble : code.toNat ≤ 15) :
    afterLiterals source room produced total code sequences =
      LZ4Block.closeLiterals source room.toNat produced.toNat total.toNat code.toNat
        (sequences ≤ 1) := by
  cases source with
  | nil =>
    have zero : room = 0 ↔ room.toNat = 0 := by rw [← UInt32.toNat_inj]; rfl
    have less : total.toNat < 5 ↔ ¬5 ≤ total.toNat := by omega
    have later : 1 < sequences.toNat ↔ ¬sequences.toNat ≤ 1 := by omega
    by_cases hz : room.toNat = 0 <;>
      by_cases hs : sequences.toNat ≤ 1 <;> by_cases ht : 5 ≤ total.toNat <;>
      simp only [afterLiterals, LZ4Block.closeLiterals, ne_eq, zero, UInt32.lt_iff_toNat_lt,
        UInt32.le_iff_toNat_le, UInt32.reduceToNat, later, less, hz, hs, ht] <;> rfl
  | cons lo more =>
    cases more with
    | nil => rfl
    | cons hi rest =>
      by_cases enough : (12 : Nat) ≤ room.toNat
      · have room12 : ¬room < 12 := by
          simpa [UInt32.lt_iff_toNat_lt] using Nat.not_lt.mpr enough
        have room5 : (5 : UInt32) ≤ room := by
          simp only [UInt32.le_iff_toNat_le, UInt32.reduceToNat]
          omega
        have left : (room - 5).toNat = room.toNat - 5 := by
          simp [UInt32.toNat_sub_of_le _ _ room5]
        have read := decodeLength_eq code 4 (room - 5) rest (by omega) (by
          have h : (4 : UInt32).toNat = 4 := rfl
          omega)
        have good := LZ4Window.validDistance_iff (offset lo hi) produced
        rw [offset_eq] at good
        by_cases valid : LZ4Window.validDistance (offset lo hi) produced = 1
        · have bounds := good.mp valid
          simp [afterLiterals, LZ4Block.closeLiterals, room12, enough, valid,
            bounds.1, bounds.2.1, bounds.2.2, offset_eq, read, left]
        · have bad : ¬(0 < lo.toNat + 256 * hi.toNat ∧
              lo.toNat + 256 * hi.toNat ≤ 16384 ∧ lo.toNat + 256 * hi.toNat ≤ produced.toNat) :=
            fun h => valid (good.mpr h)
          simp [afterLiterals, LZ4Block.closeLiterals, room12, valid, enough, bad, and_assoc]
      · have room12 : room < 12 := by
          simpa [UInt32.lt_iff_toNat_lt] using Nat.lt_of_not_ge enough
        simp [afterLiterals, LZ4Block.closeLiterals, room12, enough]

end P2MRCompression.CSource.LZ4
