import P2MRCompression.LZ4Block

namespace P2MRCompression.LZ4Block.Incremental

inductive Phase where
  | token (first : Bool)
  | literals (pending total matchCode : Nat) (first : Bool)
  | match (pending distance : Nat)
  | done
  deriving DecidableEq

/-- The unread input and the remaining sequence and output allowances.
History is newest first. Ring placement is handled by a separate relation. -/
structure State where
  source : Bytes
  room : Nat
  history : Bytes
  fuel : Nat
  phase : Phase

def start (wire : Bytes) (size fuel : Nat) : State :=
  ⟨wire, size, [], fuel, .token true⟩

private def finishMatch (s : State) (pending distance : Nat) : Option Bytes := do
  let expanded ← copyMatch distance pending s.history
  decodeLoop s.fuel s.source (s.room - pending) expanded false

private def finishLiterals (s : State) (total code : Nat) (first : Bool) : Option Bytes := do
  match ← closeLiterals s.source s.room s.history.length total code first with
  | .done => some s.history
  | .match rest distance count => finishMatch {s with source := rest} count distance

/-- The reference result remaining at any reachable suspension point. -/
def finish (s : State) : Option Bytes :=
  match s.phase with
  | .token first => decodeLoop s.fuel s.source s.room s.history first
  | .done => some s.history
  | .match pending distance => finishMatch s pending distance
  | .literals pending total code first =>
    finishLiterals {s with
      source := s.source.drop pending
      room := s.room - pending
      history := (s.source.take pending).reverse ++ s.history} total code first

/-- One parser action or bounded copy. Calls reaching the end of their
output span may suspend between any two actions. -/
def advance (space : Nat) (s : State) : Option State := do
  match s.phase with
  | .done => some s
  | .token first =>
    match s.fuel with
    | 0 => none
    | fuel + 1 =>
      let lits ← openLiterals s.source s.room
      some {s with
        source := lits.source
        fuel := fuel
        phase := .literals lits.count lits.count lits.matchCode first}
  | .literals 0 total code first =>
    match ← closeLiterals s.source s.room s.history.length total code first with
    | .done => some {s with phase := .done}
    | .match rest distance count =>
      some {s with source := rest, phase := .match count distance}
  | .literals (pending + 1) total code first =>
    let n := min space (pending + 1)
    some {s with
      source := s.source.drop n
      room := s.room - n
      history := (s.source.take n).reverse ++ s.history
      phase := .literals (pending + 1 - n) total code first}
  | .match 0 _ => some {s with phase := .token false}
  | .match (pending + 1) distance =>
    let n := min space (pending + 1)
    let history ← copyMatch distance n s.history
    some {s with
      room := s.room - n
      history := history
      phase := .match (pending + 1 - n) distance}

private theorem splitLiteral (wire : Bytes) (n pending : Nat) (fits : n ≤ pending) :
    (wire.drop n).drop (pending - n) = wire.drop pending ∧
    ((wire.drop n).take (pending - n)).reverse ++ (wire.take n).reverse =
      (wire.take pending).reverse := by
  have commute : n + (pending - n) = pending := by omega
  constructor
  · rw [List.drop_drop, commute]
  · rw [← List.reverse_append, ← List.take_add, commute]

/-- A parser action, a partial copy, and even an immediate rejection
preserve the reference result. The copy size is arbitrary. -/
theorem advance_eq (space : Nat) (s : State) :
    (advance space s).bind finish = finish s := by
  cases s with
  | mk source room history fuel phase =>
    cases phase with
    | done => rfl
    | token first =>
      cases fuel with
      | zero => rfl
      | succ fuel =>
        simp only [advance, finish, decodeLoop_token]
        cases openLiterals source room <;> rfl
    | literals pending total code first =>
      cases pending with
      | zero =>
        simp only [advance, finish, finishLiterals, List.drop_zero, Nat.sub_zero,
          List.take_zero, List.reverse_nil, List.nil_append]
        cases closeLiterals source room history.length total code first with
        | none => rfl
        | some tail => cases tail <;> rfl
      | succ pending =>
        let n := min space (pending + 1)
        have fits : n ≤ pending + 1 := Nat.min_le_right _ _
        have pieces := splitLiteral source n (pending + 1) fits
        have remaining : room - n - (pending + 1 - n) = room - (pending + 1) := by omega
        change finishLiterals
          ⟨(source.drop n).drop (pending + 1 - n), room - n - (pending + 1 - n),
            ((source.drop n).take (pending + 1 - n)).reverse ++
              ((source.take n).reverse ++ history), fuel,
            .literals (pending + 1 - n) total code first⟩ total code first = _
        rw [← List.append_assoc, pieces.1, pieces.2, remaining]
        rfl
    | «match» pending distance =>
      cases pending with
      | zero => simp [advance, finish, finishMatch, copyMatch]
      | succ pending =>
        let n := min space (pending + 1)
        have fits : n ≤ pending + 1 := Nat.min_le_right _ _
        have remaining : room - n - (pending + 1 - n) = room - (pending + 1) := by omega
        have splitCopy := copyMatch_add distance n (pending + 1 - n) history
        have add : n + (pending + 1 - n) = pending + 1 := by omega
        rw [add] at splitCopy
        simp only [advance, finish, finishMatch]
        change ((copyMatch distance n history).bind _).bind finish =
          (copyMatch distance (pending + 1) history).bind _
        rw [splitCopy]
        dsimp [n] at remaining
        cases copyMatch distance n history <;> simp [finish, finishMatch, remaining, n]

theorem start_eq (wire : Bytes) (size fuel : Nat) (fits : size ≤ 4000000) :
    (finish (start wire size fuel)).map List.reverse = decode wire size fuel := by
  simp [start, finish, decode, fits]

/-- A complete run may choose a new copy bound at each action. -/
inductive Returns : State → Option Bytes → Prop where
  | done (s : State) (finished : s.phase = .done) : Returns s (some s.history)
  | reject {s : State} (space : Nat) (failed : advance space s = none) : Returns s none
  | more {s t : State} {output : Option Bytes} (space : Nat)
      (next : advance space s = some t) (rest : Returns t output) : Returns s output

theorem Returns.eq_finish {s : State} {output : Option Bytes} (run : Returns s output) :
    output = finish s := by
  induction run with
  | done s finished => simp [finish, finished]
  | @reject s space failed => simpa [failed] using advance_eq space s
  | @more s _ _ space next _ ih =>
    rw [ih]
    simpa [next] using advance_eq space s

theorem Returns.eq_decode {wire : Bytes} {size fuel : Nat} {out : Option Bytes}
    (bounded : size ≤ 4000000) (run : Returns (start wire size fuel) out) :
    out.map List.reverse = decode wire size fuel := by
  rw [run.eq_finish]
  exact start_eq wire size fuel bounded

/-- All pending reads and writes fit, and a match reads initialized history.
A literal's total length survives suspensions for the final-tail check. -/
def State.Valid (size : Nat) (s : State) : Prop :=
  s.history.length + s.room = size ∧
    match s.phase with
    | .token _ => True
    | .literals n total code _ =>
      n ≤ s.room ∧ n ≤ s.source.length ∧ n ≤ total ∧ total ≤ size ∧ code ≤ 15
    | .match n distance =>
      n ≤ s.room ∧ 0 < distance ∧ distance ≤ 16384 ∧ distance ≤ s.history.length
    | .done => s.room = 0

theorem start_valid (source : Bytes) (size fuel : Nat) : (start source size fuel).Valid size := by
  simp [start, State.Valid]

private theorem close_done {source : Bytes} {room produced total code : Nat}
    {first : Bool} (ok : closeLiterals source room produced total code first = some .done) :
    room = 0 := by
  cases source with
  | nil =>
    simp [closeLiterals] at ok
    exact ok.1
  | cons lo rest =>
    cases rest with
    | nil => simp [closeLiterals] at ok
    | cons hi rest =>
      simp only [closeLiterals] at ok
      split at ok <;> try contradiction
      generalize readLength code 4 (room - 5) rest = parsed at ok
      cases parsed <;> simp [Option.bind] at ok

theorem advance_valid {s t : State} {space size : Nat} (valid : s.Valid size)
    (ok : advance space s = some t) : t.Valid size := by
  obtain ⟨source, room, history, fuel, phase⟩ := s
  cases phase with
  | done =>
    cases ok
    exact valid
  | token first =>
    dsimp [State.Valid] at valid
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      cases read : openLiterals source room with
      | none => simp [advance, read, Option.bind] at ok
      | some lits =>
        obtain ⟨inRoom, inSource, code⟩ := openLiterals_bounds read
        simp [advance, read, Option.bind] at ok
        subst t
        exact ⟨valid.1, inRoom, inSource, Nat.le_refl _, by have := valid.1; omega, code⟩
  | literals pending total code first =>
    dsimp [State.Valid] at valid
    obtain ⟨sizeEq, inRoom, inSource, leTotal, totalBound, codeBound⟩ := valid
    cases pending with
    | zero =>
      cases endOf : closeLiterals source room history.length total code first with
      | none => simp [advance, endOf, Option.bind] at ok
      | some endPhase =>
        cases endPhase with
        | done =>
          simp [advance, endOf, Option.bind] at ok
          subst t
          exact ⟨sizeEq, close_done endOf⟩
        | «match» suffix distance count =>
          simp [advance, endOf, Option.bind] at ok
          subst t
          obtain ⟨tailRoom, bounds⟩ := closeLiterals_match_bounds endOf
          exact ⟨sizeEq, Nat.le_trans (Nat.le_add_right count 5) tailRoom, bounds⟩
    | succ pending =>
      cases ok
      let n := min space (pending + 1)
      have np : n ≤ pending + 1 := Nat.min_le_right _ _
      change ((source.take n).reverse ++ history).length + (room - n) = size ∧ _
      constructor
      · simp [Nat.min_eq_left (show n ≤ source.length by omega)]
        omega
      · change pending + 1 - n ≤ room - n ∧
          pending + 1 - n ≤ (source.drop n).length ∧
          pending + 1 - n ≤ total ∧ total ≤ size ∧ code ≤ 15
        simp only [List.length_drop]
        exact ⟨by omega, by omega, by omega, totalBound, codeBound⟩
  | «match» pending distance =>
    dsimp [State.Valid] at valid
    obtain ⟨sizeEq, inRoom, distancePos, window, initialized⟩ := valid
    cases pending with
    | zero =>
      cases ok
      exact ⟨sizeEq, trivial⟩
    | succ pending =>
      let n := min space (pending + 1)
      have np : n ≤ pending + 1 := Nat.min_le_right _ _
      cases copied : copyMatch distance n history with
      | none => simp [advance, ← show n = min space (pending + 1) from rfl, copied, Option.bind] at ok
      | some expanded =>
        have grown := copyMatch_length copied
        simp [advance, ← show n = min space (pending + 1) from rfl, copied, Option.bind] at ok
        subst t
        change expanded.length + (room - n) = size ∧
          pending + 1 - n ≤ room - n ∧ 0 < distance ∧ distance ≤ 16384 ∧ distance ≤ expanded.length
        exact ⟨by omega, by omega, distancePos, window, by omega⟩

private def Phase.rank : Phase → Nat
  | .literals .. => 2
  | .match .. => 1
  | _ => 0

def State.rank (s : State) : Nat :=
  3 * (s.fuel + s.room) + s.phase.rank

/-- Parsing a token spends a sequence, copying spends output room, and
closing a copy with zero pending bytes advances the phase. -/
theorem advance_decreases {s t : State} {space size : Nat} (valid : s.Valid size)
    (active : s.phase ≠ .done) (positive : 0 < space) (ok : advance space s = some t) :
    t.rank < s.rank := by
  obtain ⟨source, room, history, fuel, phase⟩ := s
  cases phase with
  | done => exact False.elim (active rfl)
  | token first =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      cases read : openLiterals source room with
      | none => simp [advance, read, Option.bind] at ok
      | some lits =>
        simp [advance, read, Option.bind] at ok
        subst t
        simp [State.rank, Phase.rank]
        omega
  | literals pending total code first =>
    dsimp [State.Valid] at valid
    cases pending with
    | zero =>
      cases endOf : closeLiterals source room history.length total code first with
      | none => simp [advance, endOf, Option.bind] at ok
      | some endPhase =>
        cases endPhase <;> simp [advance, endOf, Option.bind] at ok <;> subst t <;>
          simp [State.rank, Phase.rank]
    | succ pending =>
      cases ok
      have n : 0 < min space (pending + 1) := by omega
      simp [State.rank, Phase.rank]
      have := valid.2.1
      omega
  | «match» pending distance =>
    dsimp [State.Valid] at valid
    cases pending with
    | zero =>
      cases ok
      simp [State.rank, Phase.rank]
    | succ pending =>
      have n : 0 < min space (pending + 1) := by omega
      cases copied : copyMatch distance (min space (pending + 1)) history with
      | none => simp [advance, copied, Option.bind] at ok
      | some expanded =>
        simp [advance, copied, Option.bind] at ok
        subst t
        simp [State.rank, Phase.rank]
        have := valid.2.1
        omega

theorem returns (chooseSpace : State → Nat) (positive : ∀ s, 0 < chooseSpace s)
    (s : State) {size : Nat} (valid : s.Valid size) :
    Returns s (finish s) := by
  by_cases done : s.phase = .done
  · have eq : finish s = some s.history := by simp [finish, done]
    rw [eq]
    exact .done s done
  · cases next : advance (chooseSpace s) s with
    | none =>
      have eq := advance_eq (chooseSpace s) s
      rw [next] at eq
      exact eq ▸ .reject _ next
    | some t =>
      have smaller := advance_decreases valid done (positive s) next
      have rest := returns chooseSpace positive t (advance_valid valid next)
      have eq : finish t = finish s := by simpa [next] using advance_eq (chooseSpace s) s
      exact eq ▸ .more _ next rest
termination_by s.rank

def Phase.pending : Phase → Nat
  | .literals count .. | .match count _ => count
  | _ => 0

def Phase.isToken : Phase → Bool
  | .token _ => true
  | _ => false

def Phase.canClose : Phase → Bool
  | .literals count .. | .match count _ => count = 0
  | _ => false

def stage (enabled : Bool) (space : Nat) (s : State) : Option State :=
  if enabled then advance space s else some s

/-- The token parser runs before the copy, and an exhausted literal or
match is closed before returning the span, even at an exact boundary. -/
def iteration (space : Nat) (s : State) : Option State := do
  let prepared ← stage s.phase.isToken 0 s
  let copied ← stage (prepared.phase.pending > 0) space prepared
  stage copied.phase.canClose 0 copied

private theorem stage_eq (enabled : Bool) (space : Nat) (s : State) :
    (stage enabled space s).bind finish = finish s := by
  cases enabled
  · rfl
  · exact advance_eq space s

theorem iteration_eq (space : Nat) (s : State) :
    (iteration space s).bind finish = finish s := by
  simp only [iteration, Bind.bind, Option.bind_assoc, stage_eq]

theorem stage_valid {s t : State} {space size : Nat} {enabled : Bool}
    (valid : s.Valid size) (ok : stage enabled space s = some t) : t.Valid size := by
  cases enabled
  · cases ok
    exact valid
  · exact advance_valid valid ok

theorem stage_suffix {s t : State} {space : Nat} {enabled : Bool}
    (ok : stage enabled space s = some t) : t.source <:+ s.source := by
  cases enabled
  · cases ok
    exact List.suffix_rfl
  · dsimp [stage] at ok
    cases phase : s.phase with
    | done =>
      simp [advance, phase] at ok
      subst t
      exact List.suffix_rfl
    | token first =>
      cases fuel : s.fuel with
      | zero => simp [advance, phase, fuel] at ok
      | succ fuel =>
        cases read : openLiterals s.source s.room with
        | none => simp [advance, phase, fuel, read, Option.bind] at ok
        | some l =>
          simp [advance, phase, fuel, read, Option.bind] at ok
          subst t
          exact openLiterals_suffix read
    | literals n total code first =>
      cases n with
      | zero =>
        cases closed : closeLiterals s.source s.room s.history.length total code first with
        | none => simp [advance, phase, closed, Option.bind] at ok
        | some tail =>
          cases tail with
          | done =>
            simp [advance, phase, closed, Option.bind] at ok
            subst t
            exact List.suffix_rfl
          | «match» rest distance count =>
            simp [advance, phase, closed, Option.bind] at ok
            subst t
            exact closeLiterals_suffix closed
      | succ n =>
        simp [advance, phase] at ok
        subst t
        exact ⟨_, List.take_append_drop _ _⟩
    | «match» n distance =>
      cases n with
      | zero =>
        simp [advance, phase] at ok
        subst t
        exact List.suffix_rfl
      | succ n =>
        cases copy : copyMatch distance (min space (n + 1)) s.history with
        | none => simp [advance, phase, copy, Option.bind] at ok
        | some bytes =>
          simp [advance, phase, copy, Option.bind] at ok
          subst t
          exact List.suffix_rfl

/-- Relate the abstract remaining budget and first-sequence flag to the
native counter `sequenceLimit - fuel`. -/
def State.Counts (limit : Nat) (s : State) : Prop :=
  s.fuel ≤ limit ∧
    match s.phase with
    | .token first => first = decide (s.fuel = limit)
    | .literals _ _ _ first => s.fuel < limit ∧ first = decide (s.fuel + 1 = limit)
    | .match .. | .done => s.fuel < limit

theorem start_counts (wire : Bytes) (size fuel : Nat) : (start wire size fuel).Counts fuel := by
  simp [start, State.Counts]

theorem stage_counts {s t : State} {space limit : Nat} {enabled : Bool}
    (counts : s.Counts limit) (ok : stage enabled space s = some t) : t.Counts limit := by
  cases enabled
  · cases ok
    exact counts
  · dsimp [stage] at ok
    cases phase : s.phase with
    | done =>
      simp [advance, phase] at ok
      subst t
      exact counts
    | token first =>
      cases fEq : s.fuel with
      | zero => simp [advance, phase, fEq] at ok
      | succ fuel =>
        cases read : openLiterals s.source s.room with
        | none => simp [advance, phase, fEq, read, Option.bind] at ok
        | some l =>
          simp [advance, phase, fEq, read, Option.bind] at ok
          subst t
          obtain ⟨bound, firstSequence⟩ := counts
          rw [fEq] at bound
          simp only [phase, fEq] at firstSequence
          change fuel ≤ limit ∧ fuel < limit ∧ first = decide (fuel + 1 = limit)
          exact ⟨by omega, by omega, firstSequence⟩
    | literals n total code first =>
      have seq : s.fuel < limit ∧ first = decide (s.fuel + 1 = limit) := by
        simpa only [phase] using counts.2
      cases n with
      | zero =>
        cases closed : closeLiterals s.source s.room s.history.length total code first with
        | none => simp [advance, phase, closed, Option.bind] at ok
        | some tail =>
          cases tail <;> simp [advance, phase, closed, Option.bind] at ok <;> subst t <;>
            exact ⟨counts.1, seq.1⟩
      | succ n =>
        simp [advance, phase] at ok
        subst t
        exact ⟨counts.1, seq⟩
    | «match» n distance =>
      have used : s.fuel < limit := by simpa only [phase] using counts.2
      cases n with
      | zero =>
        simp [advance, phase] at ok
        subst t
        exact ⟨counts.1, by simp [Nat.ne_of_lt used]⟩
      | succ n =>
        cases copy : copyMatch distance (min space (n + 1)) s.history with
        | none => simp [advance, phase, copy, Option.bind] at ok
        | some bytes =>
          simp [advance, phase, copy, Option.bind] at ok
          subst t
          exact ⟨counts.1, used⟩

theorem iteration_valid {s t : State} {space size : Nat} (valid : s.Valid size)
    (ok : iteration space s = some t) : t.Valid size := by
  simp only [iteration, Bind.bind] at ok
  cases pre : stage s.phase.isToken 0 s with
  | none => simp [pre] at ok
  | some p =>
    cases copy : stage (p.phase.pending > 0) space p with
    | none => simp [pre, copy] at ok
    | some q =>
      simp [pre, copy] at ok
      exact stage_valid (stage_valid (stage_valid valid pre) copy) ok

theorem iteration_suffix {s t : State} {space : Nat} (ok : iteration space s = some t) :
    t.source <:+ s.source := by
  simp only [iteration, Bind.bind] at ok
  cases pre : stage s.phase.isToken 0 s with
  | none => simp [pre] at ok
  | some p =>
    cases copy : stage (p.phase.pending > 0) space p with
    | none => simp [pre, copy] at ok
    | some q =>
      simp [pre, copy] at ok
      exact ((stage_suffix ok).trans (stage_suffix copy)).trans (stage_suffix pre)

theorem iteration_counts {s t : State} {space limit : Nat} (counts : s.Counts limit)
    (ok : iteration space s = some t) : t.Counts limit := by
  simp only [iteration, Bind.bind] at ok
  cases pre : stage s.phase.isToken 0 s with
  | none => simp [pre] at ok
  | some p =>
    cases copy : stage (p.phase.pending > 0) space p with
    | none => simp [pre, copy] at ok
    | some q =>
      simp [pre, copy] at ok
      exact stage_counts (stage_counts (stage_counts counts pre) copy) ok

/-- An administrative action has the same rank decrease even though
it needs no room in the current output span. -/
private theorem stage_rank {s t : State} {space size : Nat} {enabled : Bool}
    (valid : s.Valid size) (active : s.phase ≠ .done)
    (room : s.phase.pending > 0 → 0 < space)
    (ok : stage enabled space s = some t) :
    t.rank ≤ s.rank ∧ (enabled = true → t.rank < s.rank) := by
  cases enabled
  · cases ok
    exact ⟨Nat.le_refl _, by simp⟩
  · have step : advance space s = some t := ok
    have less : t.rank < s.rank := by
      by_cases hasRoom : 0 < space
      · exact advance_decreases valid active hasRoom step
      · have empty : s.phase.pending = 0 := by
          have no : ¬0 < s.phase.pending := fun nonzero => hasRoom (room nonzero)
          omega
        have same : advance 1 s = advance space s := by
          cases s with
          | mk source room history fuel phase =>
            cases phase <;> simp_all [Phase.pending, advance]
        exact advance_decreases valid active (by decide : 0 < (1 : Nat)) (same.trans step)
    exact ⟨Nat.le_of_lt less, fun _ => less⟩

private theorem stage_done {s t : State} {space : Nat} {enabled : Bool}
    (done : s.phase = .done) (ok : stage enabled space s = some t) : s = t := by
  cases enabled <;> simpa [stage, advance, done] using ok

theorem iteration_rank {s t : State} {space size : Nat} (valid : s.Valid size)
    (active : s.phase ≠ .done) (room : 0 < space)
    (ok : iteration space s = some t) : t.rank < s.rank := by
  simp only [iteration, Bind.bind] at ok
  cases pre : stage s.phase.isToken 0 s with
  | none => simp [pre] at ok
  | some p =>
    cases copy : stage (p.phase.pending > 0) space p with
    | none => simp [pre, copy] at ok
    | some q =>
      simp [pre, copy] at ok
      have pValid := stage_valid valid pre
      have qValid := stage_valid pValid copy
      have qLe : t.rank ≤ q.rank := by
        by_cases close : q.phase.canClose = true
        · have empty : q.phase.pending = 0 := by cases h : q.phase <;> simp_all [Phase.canClose, Phase.pending]
          have live : q.phase ≠ .done := by intro h; simp [h, Phase.canClose] at close
          exact (stage_rank qValid live (by simp [empty]) ok).1
        · have eq : q = t := by simpa [stage, close] using ok
          exact eq ▸ Nat.le_refl _
      by_cases tok : s.phase.isToken = true
      · have empty : s.phase.pending = 0 := by cases h : s.phase <;> simp_all [Phase.isToken, Phase.pending]
        have pLess := (stage_rank valid active (by simp [empty]) pre).2 tok
        have copyLe : q.rank ≤ p.rank := by
          by_cases done : p.phase = .done
          · rw [stage_done done copy]
            exact Nat.le_refl _
          · exact (stage_rank pValid done (fun _ => room) copy).1
        omega
      · have eq : s = p := by simpa [stage, tok] using pre
        subst p
        by_cases pending : s.phase.pending > 0
        · have less := (stage_rank valid active (fun _ => room) copy).2 (by simp [pending])
          omega
        · have eq : s = q := by simpa [stage, pending] using copy
          subst q
          have closes : s.phase.canClose = true := by
            cases h : s.phase <;> simp_all [Phase.isToken, Phase.pending, Phase.canClose]
          have less := (stage_rank valid active (by omega) ok).2 closes
          exact less

theorem stage_growth {s t : State} {space size : Nat} {enabled : Bool}
    (valid : s.Valid size) (ok : stage enabled space s = some t) :
    t.history.length = s.history.length + (if enabled then min space s.phase.pending else 0) := by
  cases enabled
  · cases ok
    simp
  obtain ⟨source, room, history, fuel, phase⟩ := s
  dsimp [stage] at ok
  cases phase with
  | done => cases ok; simp [Phase.pending]
  | token first =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      cases pre : openLiterals source room with
      | none => simp [advance, pre, Option.bind] at ok
      | some lits =>
        simp [advance, pre, Option.bind] at ok
        subst t
        simp [Phase.pending]
  | literals pending total code first =>
    dsimp [State.Valid] at valid
    cases pending with
    | zero =>
      cases h : closeLiterals source room history.length total code first with
      | none => simp [advance, h, Option.bind] at ok
      | some tail =>
        cases tail <;> simp [advance, h, Option.bind] at ok <;> subst t <;> simp [Phase.pending]
    | succ n =>
      cases ok
      have fit : min space (n + 1) ≤ source.length := by have := valid.2.2.1; omega
      simp [Phase.pending, Nat.min_eq_left fit, Nat.add_comm]
  | «match» pending distance =>
    cases pending with
    | zero => cases ok; simp [Phase.pending]
    | succ n =>
      cases moved : copyMatch distance (min space (n + 1)) history with
      | none => simp [advance, moved, Option.bind] at ok
      | some expanded =>
        simp [advance, moved, Option.bind] at ok
        subst t
        exact copyMatch_length moved

/-- The C break on a nonzero remainder before closing a phase occurs
only when the current pull has used all its output space. -/
theorem pending_fills_span {s t : State} {space size : Nat} (valid : s.Valid size)
    (ok : stage (s.phase.pending > 0) space s = some t) (pending : 0 < t.phase.pending) :
    t.history.length = s.history.length + space := by
  have grew := stage_growth valid ok
  cases phase : s.phase with
  | token | done => simp [phase, stage, Phase.pending] at ok; subst t; simp [phase, Phase.pending] at pending
  | literals n total code first =>
    cases n with
    | zero => simp [phase, stage, Phase.pending] at ok; subst t; simp [phase, Phase.pending] at pending
    | succ n =>
      simp [phase, stage, Phase.pending, advance] at ok
      subst t
      simp [Phase.pending] at pending
      have exhausted : min space (n + 1) = space := by omega
      simpa [phase, Phase.pending, exhausted] using grew
  | «match» n distance =>
    cases n with
    | zero => simp [phase, stage, Phase.pending] at ok; subst t; simp [phase, Phase.pending] at pending
    | succ n =>
      cases copied : copyMatch distance (min space (n + 1)) s.history with
      | none => simp [phase, stage, Phase.pending, advance, copied, Option.bind] at ok
      | some bytes =>
        simp [phase, stage, Phase.pending, advance, copied, Option.bind] at ok
        subst t
        simp [Phase.pending] at pending
        have exhausted : min space (n + 1) = space := by omega
        simpa [phase, Phase.pending, exhausted] using grew

theorem iteration_growth {s t : State} {space size : Nat} (valid : s.Valid size)
    (ok : iteration space s = some t) :
    s.history.length ≤ t.history.length ∧ t.history.length ≤ s.history.length + space := by
  simp only [iteration, Bind.bind] at ok
  cases pre : stage s.phase.isToken 0 s with
  | none => simp [pre] at ok
  | some p =>
    cases copy : stage (p.phase.pending > 0) space p with
    | none => simp [pre, copy] at ok
    | some q =>
      simp [pre, copy] at ok
      have pValid := stage_valid valid pre
      have qValid := stage_valid pValid copy
      have same : p.history.length = s.history.length := by
        simpa using stage_growth valid pre
      have same' : t.history.length = q.history.length := by
        simpa using stage_growth qValid ok
      have grew := stage_growth pValid copy
      split at grew <;> omega

/-- A call stops after closing an exhausted copy at the target, when it
reaches DONE, or when a parser guard rejects. Each new call gets its
own target and starts at a contiguous span in the ring. -/
inductive Pulls (target : Nat) : State → Option State → Prop where
  | stop {s : State} (finished : s.phase = .done ∨ target ≤ s.history.length) :
      Pulls target s (some s)
  | reject {s : State} (active : s.phase ≠ .done) (room : s.history.length < target)
      (failed : iteration (target - s.history.length) s = none) : Pulls target s none
  | more {s t : State} {out : Option State} (active : s.phase ≠ .done)
      (room : s.history.length < target) (next : iteration (target - s.history.length) s = some t)
      (rest : Pulls target t out) : Pulls target s out

theorem Pulls.eq_finish {target : Nat} {s : State} {out : Option State}
    (run : Pulls target s out) : out.bind finish = finish s := by
  induction run with
  | stop => rfl
  | @reject s _ _ failed => simpa [failed] using iteration_eq (target - s.history.length) s
  | @more s _ _ _ _ next _ ih =>
    rw [ih]
    simpa [next] using iteration_eq (target - s.history.length) s

theorem Pulls.bounds {target size : Nat} {s t : State} {out : Option State}
    (run : Pulls target s out) (result : out = some t)
    (valid : s.Valid size) (fits : s.history.length ≤ target) :
    t.Valid size ∧ s.history.length ≤ t.history.length ∧ t.history.length ≤ target ∧
      (t.phase = .done ∨ t.history.length = target) := by
  induction run with
  | stop stopped =>
    cases result
    exact ⟨valid, Nat.le_refl _, fits, stopped.elim Or.inl (fun h => Or.inr (by omega))⟩
  | reject => contradiction
  | more _ _ next _ ih =>
    have grew := iteration_growth valid next
    obtain ⟨valid', h₁, h₂, h₃⟩ := ih result (iteration_valid valid next) (by omega)
    exact ⟨valid', by omega, h₂, h₃⟩

theorem pulls (target size : Nat) (s : State) (valid : s.Valid size) :
    ∃ out, Pulls target s out := by
  if stopped : s.phase = .done ∨ target ≤ s.history.length then exact ⟨_, .stop stopped⟩
  else
    have active : s.phase ≠ .done := fun done => stopped (.inl done)
    have room : s.history.length < target := by
      have enough : ¬target ≤ s.history.length := fun endOf => stopped (.inr endOf)
      omega
    cases next : iteration (target - s.history.length) s with
    | none => exact ⟨_, .reject active room next⟩
    | some t =>
      have rank := iteration_rank valid active (by omega) next
      obtain ⟨out, rest⟩ := pulls target size t (iteration_valid valid next)
      exact ⟨out, .more active room next rest⟩
termination_by s.rank

end P2MRCompression.LZ4Block.Incremental
