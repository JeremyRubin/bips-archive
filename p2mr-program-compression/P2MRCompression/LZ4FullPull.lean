import P2MRCompression.LZ4Incremental

namespace P2MRCompression.LZ4Block.Incremental

private def State.TailRoom (s : State) : Prop :=
  match s.phase with
  | .match pending _ => pending + 5 ≤ s.room
  | _ => True

private theorem prepare_tail {s p : State} (tail : s.TailRoom)
    (ok : stage s.phase.isToken 0 s = some p) :
    p.TailRoom ∧ p.phase.isToken = false := by
  cases phase : s.phase with
  | token first =>
    cases fuel : s.fuel with
    | zero => simp [stage, phase, advance, fuel, Phase.isToken] at ok
    | succ fuel =>
      cases opened : openLiterals s.source s.room with
      | none => simp [stage, phase, advance, fuel, opened, Phase.isToken, Option.bind] at ok
      | some lits =>
        simp [stage, phase, advance, fuel, opened, Phase.isToken, Option.bind] at ok
        subst p
        simp [State.TailRoom, Phase.isToken]
  | done | literals | «match» =>
    simp [stage, phase, Phase.isToken] at ok
    subst p
    exact ⟨tail, by simp [phase, Phase.isToken]⟩

private theorem copy_tail {p q : State} {space : Nat} (tail : p.TailRoom)
    (prepared : p.phase.isToken = false)
    (ok : stage (p.phase.pending > 0) space p = some q) :
    q.TailRoom ∧ q.phase.isToken = false := by
  cases phase : p.phase with
  | token => simp [phase, Phase.isToken] at prepared
  | done =>
    simp [stage, phase, Phase.pending] at ok
    subst q
    exact ⟨tail, prepared⟩
  | literals pending total code first =>
    cases pending <;> simp [stage, phase, Phase.pending, advance] at ok <;> subst q
    · exact ⟨tail, prepared⟩
    · simp [State.TailRoom, Phase.isToken]
  | «match» pending distance =>
    cases pending with
    | zero =>
      simp [stage, phase, Phase.pending] at ok
      subst q
      exact ⟨tail, prepared⟩
    | succ n =>
      cases copied : copyMatch distance (min space (n + 1)) p.history with
      | none => simp [stage, phase, Phase.pending, advance, copied, Option.bind] at ok
      | some bytes =>
        simp [stage, phase, Phase.pending, advance, copied, Option.bind] at ok
        subst q
        simp only [State.TailRoom, phase] at tail
        simp only [State.TailRoom, Phase.isToken, and_true]
        have fit := Nat.min_le_right space (n + 1)
        omega

private theorem close_tail {q t : State} {size : Nat} (valid : q.Valid size)
    (tail : q.TailRoom) (copied : q.phase.isToken = false)
    (ok : stage q.phase.canClose 0 q = some t) :
    t.TailRoom ∧ (t.phase = .done ∨ 0 < t.room) := by
  cases phase : q.phase with
  | token => simp [phase, Phase.isToken] at copied
  | done =>
    simp [stage, phase, Phase.canClose] at ok
    subst t
    exact ⟨tail, .inl phase⟩
  | literals pending total code first =>
    cases pending with
    | zero =>
      cases closed : closeLiterals q.source q.room q.history.length total code first with
      | none => simp [stage, phase, Phase.canClose, advance, closed, Option.bind] at ok
      | some result =>
        cases result with
        | done =>
          simp [stage, phase, Phase.canClose, advance, closed, Option.bind] at ok
          subst t
          simp [State.TailRoom]
        | «match» rest distance count =>
          simp [stage, phase, Phase.canClose, advance, closed, Option.bind] at ok
          subst t
          have bound := (closeLiterals_match_bounds closed).1
          exact ⟨bound, .inr (show 0 < q.room by omega)⟩
    | succ n =>
      simp [stage, phase, Phase.canClose] at ok
      subst t
      simp only [State.Valid, phase] at valid
      exact ⟨tail, .inr (by have := valid.2.1; omega)⟩
  | «match» pending distance =>
    have bound : pending + 5 ≤ q.room := by simpa [State.TailRoom, phase] using tail
    cases pending with
    | zero =>
      simp [stage, phase, Phase.canClose, advance] at ok
      subst t
      exact ⟨trivial, .inr (show 0 < q.room by omega)⟩
    | succ n =>
      simp [stage, phase, Phase.canClose] at ok
      subst t
      exact ⟨tail, .inr (by omega)⟩

private theorem iteration_tail {s t : State} {space size : Nat}
    (valid : s.Valid size) (tail : s.TailRoom) (ok : iteration space s = some t) :
    t.TailRoom ∧ (t.phase = .done ∨ 0 < t.room) := by
  simp only [iteration, Bind.bind] at ok
  cases pre : stage s.phase.isToken 0 s with
  | none => simp [pre] at ok
  | some p =>
    cases copy : stage (p.phase.pending > 0) space p with
    | none => simp [pre, copy] at ok
    | some q =>
      simp [pre, copy] at ok
      obtain ⟨pTail, prepared⟩ := prepare_tail tail pre
      obtain ⟨qTail, copied⟩ := copy_tail pTail prepared copy
      exact close_tail (stage_valid (stage_valid valid pre) copy) qTail copied ok

private theorem Pulls.tail_room {size : Nat} {s t : State} {result : Option State}
    (run : Pulls size s result) (returned : result = some t) (valid : s.Valid size)
    (tail : s.TailRoom) (boundary : s.phase = .done ∨ 0 < s.room) :
    t.phase = .done := by
  induction run with
  | stop stopped =>
    cases returned
    rcases stopped with done | full
    · exact done
    · exact boundary.resolve_right (by have := valid.1; omega)
  | reject => contradiction
  | more _ _ next _ ih =>
    obtain ⟨tail', boundary'⟩ := iteration_tail valid tail next
    exact ih returned (iteration_valid valid next) tail' boundary'

/-- A positive pull sized to the entire block completes it or rejects it.
Reaching the output limit leaves no unfinished match or literal. -/
theorem Pulls.full_done {wire : Bytes} {size fuel : Nat} {t : State}
    (positive : 0 < size) (run : Pulls size (start wire size fuel) (some t)) :
    t.phase = .done :=
  run.tail_room rfl (start_valid ..) trivial (.inr positive)

/-- The final state, including the unused sequence budget, is determined
by the initial decoder state and pull target. -/
theorem Pulls.deterministic {target : Nat} {s : State} {x y : Option State}
    (left : Pulls target s x) (right : Pulls target s y) : x = y := by
  induction left generalizing y with
  | stop stopped =>
    cases right with
    | stop => rfl
    | reject active room _ | more active room _ _ =>
      exact False.elim (stopped.elim active (Nat.not_le_of_gt room))
  | reject active room failed =>
    cases right with
    | stop stopped => exact False.elim (stopped.elim active (Nat.not_le_of_gt room))
    | reject => rfl
    | more _ _ next _ => rw [failed] at next; contradiction
  | more active room next _ ih =>
    cases right with
    | stop stopped => exact False.elim (stopped.elim active (Nat.not_le_of_gt room))
    | reject _ _ failed => rw [failed] at next; contradiction
    | more _ _ next' rest =>
      rw [next] at next'
      cases next'
      exact ih rest

end P2MRCompression.LZ4Block.Incremental
