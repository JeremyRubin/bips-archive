import P2MRCompression.LZ4FullPull

namespace P2MRCompression.LZ4Block.Incremental

private theorem advance_refuel {s t : State} {space : Nat}
    (ok : advance space s = some t) :
    t.fuel ≤ s.fuel ∧ ∀ budget, s.fuel - t.fuel ≤ budget →
      advance space {s with fuel := budget} =
        some {t with fuel := budget - (s.fuel - t.fuel)} := by
  cases phase : s.phase with
  | done =>
    simp [advance, phase] at ok
    subst t
    simp [advance, phase]
  | token first =>
    cases fuel : s.fuel with
    | zero => simp [advance, phase, fuel] at ok
    | succ fuel =>
      cases opened : openLiterals s.source s.room with
      | none => simp [advance, phase, fuel, opened, Option.bind] at ok
      | some lits =>
        simp [advance, phase, fuel, opened, Option.bind] at ok
        subst t
        refine ⟨by simp, ?_⟩
        intro budget funded
        cases budget with
        | zero => simp at funded
        | succ budget => simp [advance, opened, Option.bind]
  | literals pending total code first =>
    cases pending with
    | zero =>
      cases closed : closeLiterals s.source s.room s.history.length total code first with
      | none => simp [advance, phase, closed, Option.bind] at ok
      | some trailer =>
        cases trailer <;> simp [advance, phase, closed, Option.bind] at ok <;> subst t <;>
          simp [advance, closed, Option.bind]
    | succ n =>
      simp [advance, phase] at ok
      subst t
      simp [advance]
  | «match» pending distance =>
    cases pending with
    | zero =>
      simp [advance, phase] at ok
      subst t
      simp [advance]
    | succ n =>
      cases copied : copyMatch distance (min space (n + 1)) s.history with
      | none => simp [advance, phase, copied, Option.bind] at ok
      | some expanded =>
        simp [advance, phase, copied, Option.bind] at ok
        subst t
        simp [advance, copied, Option.bind]

private theorem stage_refuel {s t : State} {enabled : Bool} {space : Nat}
    (ok : stage enabled space s = some t) :
    t.fuel ≤ s.fuel ∧ ∀ budget, s.fuel - t.fuel ≤ budget →
      stage enabled space {s with fuel := budget} =
        some {t with fuel := budget - (s.fuel - t.fuel)} := by
  cases enabled
  · cases ok
    simp [stage]
  · exact advance_refuel ok

private theorem iteration_refuel {s t : State} {space : Nat}
    (ok : iteration space s = some t) :
    t.fuel ≤ s.fuel ∧ ∀ budget, s.fuel - t.fuel ≤ budget →
      iteration space {s with fuel := budget} =
        some {t with fuel := budget - (s.fuel - t.fuel)} := by
  simp only [iteration, Bind.bind] at ok
  cases prepared : stage s.phase.isToken 0 s with
  | none => simp [prepared] at ok
  | some p =>
    cases copied : stage (p.phase.pending > 0) space p with
    | none => simp [prepared, copied] at ok
    | some q =>
      simp [prepared, copied] at ok
      obtain ⟨prepLe, prepRun⟩ := stage_refuel prepared
      obtain ⟨copyLe, copyRun⟩ := stage_refuel copied
      obtain ⟨closeLe, closeRun⟩ := stage_refuel ok
      refine ⟨by omega, fun budget funded => ?_⟩
      have hpre := prepRun budget (by omega)
      have hcopy := copyRun (budget - (s.fuel - p.fuel)) (by omega)
      have hclose := closeRun (budget - (s.fuel - p.fuel) - (p.fuel - q.fuel)) (by omega)
      simp only [iteration, Bind.bind, hpre, Option.bind_some, hcopy, hclose]
      rw [show budget - (s.fuel - p.fuel) - (p.fuel - q.fuel) - (q.fuel - t.fuel) =
        budget - (s.fuel - t.fuel) by omega]

/-- A successful pull can be replayed with any allowance that covers its
actual sequence charge. Every other decoder field is preserved. -/
theorem Pulls.refuel {target : Nat} {s t : State} (run : Pulls target s (some t)) :
    t.fuel ≤ s.fuel ∧ ∀ budget, s.fuel - t.fuel ≤ budget →
      Pulls target {s with fuel := budget} (some {t with fuel := budget - (s.fuel - t.fuel)}) := by
  generalize result : (some t : Option State) = out at run
  induction run with
  | stop finished =>
    cases result
    refine ⟨Nat.le_refl _, fun budget _ => ?_⟩
    simpa using (Pulls.stop (s := {t with fuel := budget}) finished)
  | reject => contradiction
  | @more s next out active room step _ ih =>
    obtain ⟨nextLe, once⟩ := iteration_refuel step
    obtain ⟨tailLe, rest⟩ := ih result
    refine ⟨by omega, fun budget funded => ?_⟩
    have ran := Pulls.more (s := {s with fuel := budget}) active room (once budget (by omega))
      (rest (budget - (s.fuel - next.fuel)) (by omega))
    rwa [show budget - (s.fuel - next.fuel) - (next.fuel - t.fuel) =
      budget - (s.fuel - t.fuel) by omega] at ran

/-- Two successful decodes of the same block produce identical bytes and
charge the same number of sequences, even after a rewind. -/
theorem Pulls.stable {wire : Bytes} {size a b : Nat} {x y : State}
    (left : Pulls size (start wire size a) (some x))
    (right : Pulls size (start wire size b) (some y)) :
    x.history = y.history ∧ a - x.fuel = b - y.fuel := by
  let budget := a + b
  have xRun := left.refuel.2 budget (by change a - x.fuel ≤ a + b; omega)
  have yRun := right.refuel.2 budget (by change b - y.fuel ≤ a + b; omega)
  have refueled : Pulls size (start wire size budget)
      (some {x with fuel := budget - (a - x.fuel)}) := xRun
  have other : Pulls size (start wire size budget)
      (some {y with fuel := budget - (b - y.fuel)}) := yRun
  have same := refueled.deterministic other
  have history := congrArg (fun out : Option State => out.map State.history) same
  have residual := congrArg (fun out : Option State => out.map State.fuel) same
  simp only [Option.map_some, Option.some.injEq] at residual
  dsimp [budget] at residual
  exact ⟨Option.some.inj history, by omega⟩

theorem Pulls.succeeds_iff_funded {wire : Bytes} {size funded : Nat} {finished : State}
    (given : Pulls size (start wire size funded) (some finished)) (budget : Nat) :
    (∃ out, Pulls size (start wire size budget) (some out)) ↔ funded - finished.fuel ≤ budget := by
  constructor
  · rintro ⟨out, ran⟩
    rw [(given.stable ran).2]
    exact Nat.sub_le _ _
  · intro enough
    exact ⟨_, given.refuel.2 budget enough⟩

/-- A block rejected with the verifier's original credit cannot decode
on a later refill with less credit. Any successful lower-budget pull
would also have succeeded with the original credit. -/
theorem Pulls.rejects_with_less_fuel {wire : Bytes} {size high low : Nat}
    (rejected : Pulls size (start wire size high) none) (less : low ≤ high)
    {out : Option State} (ran : Pulls size (start wire size low) out) : out = none := by
  cases out with
  | none => rfl
  | some final =>
    have replay := ran.refuel.2 high (Nat.le_trans (Nat.sub_le _ _) less)
    have succeeded : Pulls size (start wire size high) (some {final with fuel := high - (low - final.fuel)}) :=
      replay
    cases rejected.deterministic succeeded

end P2MRCompression.LZ4Block.Incremental
