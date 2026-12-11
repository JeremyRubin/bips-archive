import P2MRCompression.LZ4Block

namespace P2MRCompression.LZ4Block

/-- Up to one distance can be copied from the pre-copy history in one
snapshot. Successive snapshots can use the bytes just produced. -/
theorem copyMatch_snapshot (history : Bytes) (distance n : Nat)
    (initialized : distance ≤ history.length) (fits : n ≤ distance) :
    copyMatch distance n history = some (((history.drop (distance - n)).take n) ++ history) := by
  induction n with
  | zero => simp [copyMatch]
  | succ n ih =>
    have next := ih (by omega)
    have index : distance - (n + 1) < history.length := by omega
    have offset : distance - (n + 1) + 1 = distance - n := by omega
    have prefixLen : ((history.drop (distance - n)).take n).length = n := by
      simp [Nat.min_eq_left (show n ≤ history.length - (distance - n) by omega)]
    rw [copyMatch_add, next]
    have atByte :
        (((history.drop (distance - n)).take n) ++ history)[distance - 1]? =
          some history[distance - (n + 1)] := by
      rw [List.getElem?_append_right (by omega), prefixLen,
        show distance - 1 - n = distance - (n + 1) by omega, List.getElem?_eq_getElem index]
    simp only [Option.bind, copyMatch, atByte]
    conv => rhs; rw [List.drop_eq_getElem_cons index]
    simp [offset]

/-- C's distance-one shortcut reads only the newest byte and uses it to
fill the entire requested span, including overlapping copies. -/
theorem copyMatch_repeat (byte : UInt8) (tail : Bytes) (n : Nat) :
    copyMatch 1 n (byte :: tail) = some (List.replicate n byte ++ byte :: tail) := by
  induction n generalizing tail with
  | zero => rfl
  | succ n ih =>
    change copyMatch 1 n (byte :: byte :: tail) = _
    rw [ih, List.replicate_succ', List.append_assoc]
    rfl

end P2MRCompression.LZ4Block

namespace P2MRCompression.CSource.LZ4.Ring

open LZ4Block (Bytes)

abbrev Memory := Nat → Option UInt8

/-- Only the live window has to be initialized. Logical output is in
chronological order and positions are absolute decoded offsets. -/
def Represents (capacity : Nat) (decoded : Bytes) (memory : Memory) : Prop :=
  ∀ pos, pos < decoded.length → decoded.length ≤ pos + capacity →
    memory (pos % capacity) = decoded[pos]?

/-- The effect of a contiguous copy. Source bytes are taken before the
write, as required for memmove even when the physical slices overlap. -/
def write (dst : Nat) (bytes : Bytes) (memory : Memory) : Memory :=
  fun pos => if dst ≤ pos ∧ pos < dst + bytes.length then bytes[pos - dst]? else memory pos

theorem contiguous {pos offset cap : Nat} (within : pos % cap + offset < cap) :
    (pos + offset) % cap = pos % cap + offset := by
  rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt within]

private theorem noAlias {pos later cap : Nat} (lt : pos < later) (near : later < pos + cap) :
    pos % cap ≠ later % cap := by
  have capPos : 0 < cap := by omega
  have bound := Nat.mod_lt pos capPos
  have next : later = pos + (later - pos) := by omega
  conv => rhs; rw [next, ← Nat.mod_add_mod]
  by_cases wraps : pos % cap + (later - pos) < cap
  · rw [Nat.mod_eq_of_lt wraps]
    omega
  · have reduced : (pos % cap + (later - pos)) % cap = pos % cap + (later - pos) - cap := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [reduced]
    omega

/-- A contiguous output write only overwrites expired history, including
when it ends exactly at the ring boundary. -/
theorem write_represents {cap : Nat} {decoded bytes : Bytes} {memory : Memory}
    (live : Represents cap decoded memory) (fit : decoded.length % cap + bytes.length ≤ cap) :
    Represents cap (decoded ++ bytes) (write (decoded.length % cap) bytes memory) := by
  intro p hp keep
  simp only [List.length_append] at hp keep
  by_cases old : p < decoded.length
  · have disjoint : ¬(decoded.length % cap ≤ p % cap ∧
        p % cap < decoded.length % cap + bytes.length) := by
      intro h
      let j := p % cap - decoded.length % cap
      have bound : j < bytes.length := by dsimp [j]; omega
      have within : decoded.length % cap + j < cap := by omega
      have same : (decoded.length + j) % cap = p % cap := by
        rw [contiguous within]
        dsimp [j]
        omega
      exact noAlias (by omega : p < decoded.length + j) (by omega) same.symm
    rw [write, if_neg disjoint, List.getElem?_append_left old]
    exact live p old (by omega)
  · let j := p - decoded.length
    have index : p = decoded.length + j := by dsimp [j]; omega
    have len : j < bytes.length := by dsimp [j]; omega
    have address : p % cap = decoded.length % cap + j := by
      conv => lhs; rw [index]
      exact contiguous (by omega)
    rw [write, address, if_pos (by omega), List.getElem?_append_right (by omega)]
    rw [Nat.add_sub_cancel_left]

/-- All source bytes in a match piece agree with the logical window
before the corresponding memmove. -/
theorem read_piece {cap distance count : Nat} {decoded : Bytes} {memory : Memory}
    (live : Represents cap decoded memory) (initialized : distance ≤ decoded.length)
    (window : distance ≤ cap) (snapshot : count ≤ distance)
    (sourceFit : (decoded.length - distance) % cap + count ≤ cap)
    (j : Nat) (inside : j < count) :
    memory ((decoded.length - distance) % cap + j) = decoded[decoded.length - distance + j]? := by
  rw [← contiguous (by omega : (decoded.length - distance) % cap + j < cap)]
  exact live _ (by omega) (by omega)

/-- The bytes read by a bounded memmove refine one logical match piece.
The conclusion reestablishes the window relation for the next piece. -/
theorem move_piece {cap distance count : Nat} {history : Bytes} {memory : Memory}
    (live : Represents cap history.reverse memory) (initialized : distance ≤ history.length)
    (window : distance ≤ cap) (snapshot : count ≤ distance)
    (srcFit : (history.length - distance) % cap + count ≤ cap)
    (dstFit : history.length % cap + count ≤ cap) :
    ∃ bytes output, bytes.length = count ∧
      (∀ j < count, memory ((history.length - distance) % cap + j) = bytes[j]?) ∧
      LZ4Block.copyMatch distance count history = some output ∧
      Represents cap output.reverse (write (history.length % cap) bytes memory) := by
  let bytes := (history.reverse.drop (history.length - distance)).take count
  have size : bytes.length = count := by
    simp [bytes, Nat.min_eq_left (show count ≤ history.length - (history.length - distance) by omega)]
  have reads (j : Nat) (hj : j < count) :
      memory ((history.length - distance) % cap + j) = bytes[j]? := by
    rw [List.getElem?_take_of_lt hj, List.getElem?_drop]
    have fit : (history.reverse.length - distance) % cap + count ≤ cap := by simpa using srcFit
    have bound : distance ≤ history.reverse.length := by simpa using initialized
    simpa using read_piece live bound window snapshot fit j hj
  have copied := LZ4Block.copyMatch_snapshot history distance count initialized snapshot
  have reversePiece : ((history.drop (distance - count)).take count).reverse = bytes := by
    rw [List.reverse_take, List.reverse_drop, List.drop_take]
    have pos : (history.drop (distance - count)).length - count = history.length - distance := by
      simp only [List.length_drop]
      omega
    have len : history.length - (distance - count) - (history.length - distance) = count := by omega
    rw [pos, len]
  refine ⟨bytes, _, size, reads, copied, ?_⟩
  rw [List.reverse_append, reversePiece]
  simpa using write_represents live (by simpa [size] using dstFit)

/-- The distance-one fast path is a bounded memset using an initialized
byte. Its written window agrees with the overlapping reference copy. -/
theorem fill_piece {cap count : Nat} {byte : UInt8} {tail : Bytes} {memory : Memory}
    (live : Represents cap (byte :: tail).reverse memory) (positive : 0 < cap)
    (dstFit : (byte :: tail).length % cap + count ≤ cap) :
    memory (((byte :: tail).length - 1) % cap) = some byte ∧
      LZ4Block.copyMatch 1 count (byte :: tail) = some (List.replicate count byte ++ byte :: tail) ∧
      Represents cap (List.replicate count byte ++ byte :: tail).reverse
        (write ((byte :: tail).length % cap) (List.replicate count byte) memory) := by
  have last := live tail.length (by simp) (by simpa)
  have lookup : (byte :: tail).reverse[tail.length]? = some byte := by
    simp [List.reverse_cons]
  rw [lookup] at last
  refine ⟨by simpa using last, LZ4Block.copyMatch_repeat byte tail count, ?_⟩
  simpa [List.reverse_append] using
    write_represents (bytes := List.replicate count byte) live (by simpa using dstFit)

/-- Trace of the memmove loop, with its source and destination cursors
reconstructed from the absolute decoded position. -/
inductive Moves (cap distance : Nat) : Nat → Bytes → Memory → Bytes → Memory → Prop where
  | stop (history : Bytes) (memory : Memory) :
      Moves cap distance 0 history memory history memory
  | piece {count : Nat} {history middle output bytes : Bytes}
      {memory final : Memory}
      (n : Nat)
      (countPositive : 0 < count)
      (clipped : n = min (min count distance) (cap - (history.length - distance) % cap))
      (positive : 0 < n) (size : bytes.length = n)
      (read : ∀ j < n, memory ((history.length - distance) % cap + j) = bytes[j]?)
      (copied : LZ4Block.copyMatch distance n history = some middle)
      (rest : Moves cap distance (count - n) middle (write (history.length % cap) bytes memory) output final) :
      Moves cap distance count history memory output final

theorem Moves.copy_eq {cap distance count : Nat} {history output : Bytes} {memory final : Memory}
    (trace : Moves cap distance count history memory output final) :
    LZ4Block.copyMatch distance count history = some output := by
  induction trace with
  | stop => rfl
  | @piece count history middle output bytes memory final n _ clipped _ _ _ copied _ ih =>
    have fits : n ≤ count := by rw [clipped]; omega
    have sum : n + (count - n) = count := by omega
    rw [← sum, LZ4Block.copyMatch_add, copied]
    exact ih

theorem move_loop (cap distance count : Nat) (history : Bytes) (memory : Memory)
    (live : Represents cap history.reverse memory)
    (distancePos : 0 < distance) (initialized : distance ≤ history.length)
    (window : distance ≤ cap) (fits : history.length % cap + count ≤ cap) :
    ∃ output final, Moves cap distance count history memory output final ∧
      Represents cap output.reverse final := by
  if empty : count = 0 then
    subst count
    exact ⟨history, memory, .stop _ _, live⟩
  else
    let src := (history.length - distance) % cap
    let n := min (min count distance) (cap - src)
    have srcBound : src < cap := Nat.mod_lt _ (by omega)
    have stepPos : 0 < n := by dsimp [n]; omega
    have nfit : n ≤ count := by dsimp [n]; omega
    have srcFit : src + n ≤ cap := by dsimp [n]; omega
    obtain ⟨bytes, middle, size, read, copied, keep⟩ :=
      move_piece live initialized window (by dsimp [n]; omega) srcFit (by omega)
    have grew := LZ4Block.copyMatch_length copied
    have room : middle.length % cap + (count - n) ≤ cap := by
      by_cases remain : n < count
      · rw [grew, contiguous (by omega)]
        omega
      · simp only [show count - n = 0 by omega, Nat.add_zero]
        exact Nat.le_of_lt (Nat.mod_lt _ (by omega))
    obtain ⟨output, final, rest, liveFinal⟩ := move_loop cap distance (count - n) middle
      (write (history.length % cap) bytes memory) keep distancePos (by omega) window room
    exact ⟨output, final, .piece n (by omega) rfl stepPos size read copied rest, liveFinal⟩
termination_by count
decreasing_by omega

end P2MRCompression.CSource.LZ4.Ring
