import Std

namespace P2MRCompression.LZ4Window

@[export p2mr_lz4_literal_code]
def literalCode (token : UInt8) : UInt32 := (token / 16).toUInt32

@[export p2mr_lz4_match_code]
def matchCode (token : UInt8) : UInt32 := (token % 16).toUInt32

@[export p2mr_lz4_token]
def token (literals matchMinusFour : UInt32) : UInt8 :=
  let l := if literals ≤ 15 then literals else 15
  let m := if matchMinusFour ≤ 15 then matchMinusFour else 15
  (l * 16 + m).toUInt8

theorem token_codes (literals matchMinusFour : UInt32) :
    (literalCode (token literals matchMinusFour)).toNat = min literals.toNat 15 ∧
    (matchCode (token literals matchMinusFour)).toNat = min matchMinusFour.toNat 15 := by
  simp only [token, literalCode, matchCode, UInt32.le_iff_toNat_le, UInt32.reduceToNat]
  by_cases h : literals.toNat ≤ 15 <;> by_cases j : matchMinusFour.toNat ≤ 15 <;>
    simp [h, j, Nat.min_def, UInt32.toNat_add, UInt32.toNat_mul] <;> omega

/-- Check headroom before accumulating a continuation byte. The sentinel
lies outside any length in a P2MRCompression program. -/
@[export p2mr_lz4_extend]
def extend (len : UInt32) (byte : UInt8) (room : UInt32) : UInt32 :=
  if len ≤ room && byte.toUInt32 ≤ room - len then len + byte.toUInt32 else 0xffffffff

theorem extend_exact (len : UInt32) (byte : UInt8) (room : UInt32) :
    (extend len byte room).toNat =
      if len.toNat + byte.toNat ≤ room.toNat then len.toNat + byte.toNat else 4294967295 := by
  have bound := room.toNat_lt
  by_cases h : len ≤ room
  · have residue := UInt32.toNat_sub_of_le _ _ h
    by_cases fits : byte.toUInt32 ≤ room - len
    · have exact : len.toNat + byte.toNat ≤ room.toNat := by
        have hb := UInt32.le_iff_toNat_le.mp fits
        simp only [UInt8.toNat_toUInt32, residue] at hb
        have := UInt32.le_iff_toNat_le.mp h
        omega
      simp [extend, h, fits, exact, UInt32.toNat_add,
        Nat.mod_eq_of_lt (show len.toNat + byte.toNat < 2^32 by omega)]
    · have exact : ¬ len.toNat + byte.toNat ≤ room.toNat := by
        have hb : ¬ byte.toNat ≤ room.toNat - len.toNat := by
          simpa only [UInt32.le_iff_toNat_le, UInt8.toNat_toUInt32, residue] using fits
        omega
      simp [extend, h, fits, exact]
  · have hn : ¬ len.toNat ≤ room.toNat := by simpa [UInt32.le_iff_toNat_le] using h
    have bad : ¬ len.toNat + byte.toNat ≤ room.toNat := by omega
    simp [extend, h, bad]

@[export p2mr_lz4_valid_distance]
def validDistance (distance produced : UInt32) : UInt8 :=
  if distance != 0 && distance ≤ 16384 && distance ≤ produced then 1 else 0

theorem validDistance_iff (distance produced : UInt32) :
    validDistance distance produced = 1 ↔
      0 < distance.toNat ∧ distance.toNat ≤ 16384 ∧ distance.toNat ≤ produced.toNat := by
  have zero : distance = 0 ↔ distance.toNat = 0 := by exact UInt32.toNat_inj.symm
  simp [validDistance, UInt32.le_iff_toNat_le, zero, Nat.pos_iff_ne_zero]

/-- Clip an operation to the part of a buffer following the cursor. -/
@[export p2mr_lz4_span_length]
def spanLength (pos count endPos : UInt32) : UInt32 :=
  let room := endPos - pos
  if count ≤ room then count else room

theorem spanLength_exact (pos count endPos : UInt32) (inside : pos ≤ endPos) :
    (spanLength pos count endPos).toNat = min count.toNat (endPos.toNat - pos.toNat) := by
  have room := UInt32.toNat_sub_of_le _ _ inside
  simp only [spanLength, UInt32.le_iff_toNat_le, room, Nat.min_def]
  split <;> omega

theorem spanLength_bounded (pos count endPos : UInt32) (inside : pos ≤ endPos) :
    (spanLength pos count endPos).toNat ≤ count.toNat ∧
    pos.toNat + (spanLength pos count endPos).toNat ≤ endPos.toNat := by
  rw [spanLength_exact _ _ _ inside]
  have := UInt32.le_iff_toNat_le.mp inside
  omega

/-- The C decoder copies a snapshot of at most one distance at a time.
Clipping at the source end keeps that snapshot contiguous in the ring. -/
@[export p2mr_lz4_match_piece]
def matchPiece (src count distance capacity : UInt32) : UInt32 :=
  spanLength src (if count ≤ distance then count else distance) capacity

theorem matchPiece_exact (src count distance capacity : UInt32) (inside : src ≤ capacity) :
    (matchPiece src count distance capacity).toNat =
      min (min count.toNat distance.toNat) (capacity.toNat - src.toNat) := by
  rw [matchPiece, spanLength_exact _ _ _ inside]
  have cap : (if count ≤ distance then count else distance).toNat = min count.toNat distance.toNat := by
    rw [Nat.min_def]
    simp only [UInt32.le_iff_toNat_le]
    split <;> rfl
  rw [cap]

theorem matchPiece_bounded (src dst count distance capacity : UInt32)
    (srcInside : src.toNat < capacity.toNat) (dstRoom : dst.toNat + count.toNat ≤ capacity.toNat)
    (nonempty : 0 < count.toNat) (back : 0 < distance.toNat) :
    let piece := (matchPiece src count distance capacity).toNat
    0 < piece ∧ piece ≤ count.toNat ∧ piece ≤ distance.toNat ∧
      src.toNat + piece ≤ capacity.toNat ∧ dst.toNat + piece ≤ capacity.toNat := by
  have inside : src ≤ capacity := UInt32.le_iff_toNat_le.mpr (by omega)
  simp only [matchPiece_exact src count distance capacity inside]
  omega

/-- Every byte in a match piece comes from the already initialized
history. This also covers a distance equal to the ring capacity. -/
theorem matchPiece_initialized {produced distance capacity offset count : Nat}
    (initialized : distance ≤ produced) (window : distance ≤ capacity)
    (within : offset < count) (snapshot : count ≤ distance) :
    produced - distance + offset < produced ∧
      produced ≤ produced - distance + offset + capacity := by
  omega

@[export p2mr_lz4_ring_index]
def ringIndex (pos capacity : UInt32) : UInt32 :=
  pos &&& (capacity - 1)

theorem ringIndex_exact (pos capacity : UInt32) {shift : Nat}
    (powerOfTwo : capacity.toNat = 2^shift) :
    (ringIndex pos capacity).toNat = pos.toNat % capacity.toNat := by
  have positive : 1 ≤ capacity.toNat := by
    rw [powerOfTwo]
    exact Nat.two_pow_pos shift
  have inside : (1 : UInt32) ≤ capacity := UInt32.le_iff_toNat_le.mpr positive
  rw [ringIndex, UInt32.toNat_and, UInt32.toNat_sub_of_le _ _ inside]
  simp [powerOfTwo]

theorem matchAddress_exact (produced distance capacity : UInt32) {shift : Nat}
    (powerOfTwo : capacity.toNat = 2^shift) (initialized : distance ≤ produced) :
    (ringIndex (produced - distance) capacity).toNat =
      (produced.toNat - distance.toNat) % capacity.toNat := by
  rw [ringIndex_exact _ _ powerOfTwo, UInt32.toNat_sub_of_le _ _ initialized]

theorem pullTarget_noOverflow (produced start limit capacity : UInt32)
    (inside : start ≤ capacity) (blockSize : produced.toNat ≤ 4000000)
    (bufferSize : capacity.toNat ≤ 2^31) :
    produced.toNat + (spanLength start limit capacity).toNat < 2^32 := by
  have bound := (spanLength_bounded start limit capacity inside).2
  omega

end P2MRCompression.LZ4Window
