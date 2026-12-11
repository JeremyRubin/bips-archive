import Std

namespace P2MRCompression

/-- An equivalent size check that avoids multiplying the witness size. -/
theorem decodedSizeLimit (size witnessSize : Nat) :
    (size ≤ 4000000 ∧ (size + 15) / 16 ≤ witnessSize) ↔
      size ≤ min 4000000 (16 * witnessSize) := by
  simp only [Nat.le_min]
  omega

end P2MRCompression
