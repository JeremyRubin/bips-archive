import P2MRCompression.LZ4Window

namespace P2MRCompression.LZ4Block

abbrev Bytes := List UInt8

private def emitExtra (n : Nat) : Bytes :=
  if n < 255 then [UInt8.ofNat n] else 255 :: emitExtra (n - 255)
termination_by n
decreasing_by omega

def readExtra (room acc : Nat) : Bytes → Option (Nat × Bytes)
  | [] => none
  | byte :: rest =>
    let len := acc + byte.toNat
    if len > room then none
    else if byte.toNat = 255 then readExtra room len rest else some (len, rest)

private theorem readExtra_emit (room acc n : Nat) (suffix : Bytes) (fits : acc + n ≤ room) :
    readExtra room acc (emitExtra n ++ suffix) = some (acc + n, suffix) := by
  rw [emitExtra]
  split
  · rename_i small
    have repr : (UInt8.ofNat n).toNat = n := by
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    simp [readExtra, repr, show ¬acc + n > room by omega, show n ≠ 255 by omega]
  · rename_i large
    have next : acc + 255 + (n - 255) = acc + n := by omega
    simp only [List.cons_append, readExtra, UInt8.reduceToNat, if_true,
      if_neg (show ¬acc + 255 > room by omega)]
    rw [readExtra_emit room (acc + 255) (n - 255) suffix (by omega), next]
termination_by n
decreasing_by omega

private theorem readExtra_bounds {room acc : Nat} {input rest : Bytes} {length : Nat}
    (ok : readExtra room acc input = some (length, rest)) :
    acc ≤ length ∧ length ≤ room ∧ rest.length < input.length := by
  induction input generalizing acc with
  | nil => simp [readExtra] at ok
  | cons b input ih =>
    simp only [readExtra] at ok
    split at ok
    · contradiction
    · rename_i fits
      split at ok
      · obtain ⟨lower, bound, shorter⟩ := ih ok
        exact ⟨by omega, bound, by simp; omega⟩
      · obtain ⟨rfl, rfl⟩ := Option.some.inj ok
        exact ⟨by omega, by omega, by simp⟩

private theorem readExtra_suffix {room acc : Nat} {input rest : Bytes} {length : Nat}
    (ok : readExtra room acc input = some (length, rest)) : rest <:+ input := by
  induction input generalizing acc with
  | nil => simp [readExtra] at ok
  | cons b input ih =>
    simp only [readExtra] at ok
    split at ok
    · contradiction
    · split at ok
      · exact (ih ok).trans (List.suffix_cons b input)
      · cases ok
        exact List.suffix_cons b _

private def emitLength (n : Nat) : Bytes :=
  if n < 15 then [] else emitExtra (n - 15)

def readLength (code base room : Nat) (input : Bytes) : Option (Nat × Bytes) :=
  let len := code + base
  if len > room then none
  else if code = 15 then readExtra room len input else some (len, input)

private theorem readLength_emit (n base room : Nat) (suffix : Bytes) (fits : n + base ≤ room) :
    readLength (min n 15) base room (emitLength n ++ suffix) = some (n + base, suffix) := by
  unfold emitLength
  split
  · rename_i small
    simp [readLength, Nat.min_eq_left (by omega : n ≤ 15),
      show ¬n + base > room by omega, show n ≠ 15 by omega]
  · rename_i large
    simp only [Nat.min_eq_right (by omega : 15 ≤ n), readLength,
      if_neg (show ¬15 + base > room by omega), if_true]
    rw [readExtra_emit _ _ _ _ (by omega), show 15 + base + (n - 15) = n + base by omega]

theorem readLength_bounds {code base room length : Nat} {input rest : Bytes}
    (ok : readLength code base room input = some (length, rest)) :
    base ≤ length ∧ length ≤ room ∧ rest.length ≤ input.length := by
  simp only [readLength] at ok
  split at ok
  · contradiction
  · rename_i fits
    split at ok
    · obtain ⟨lower, bound, shorter⟩ := readExtra_bounds ok
      exact ⟨by omega, bound, by omega⟩
    · obtain ⟨rfl, rfl⟩ := Option.some.inj ok
      exact ⟨by omega, by omega, Nat.le_refl _⟩

theorem readLength_suffix {code base room length : Nat} {input rest : Bytes}
    (ok : readLength code base room input = some (length, rest)) : rest <:+ input := by
  simp only [readLength] at ok
  split at ok
  · contradiction
  · split at ok
    · exact readExtra_suffix ok
    · cases ok
      exact List.suffix_rfl

/-- The produced produced is stored newest byte first. Reading it again after
each copied byte gives the LZ4 semantics for overlapping matches. -/
def copyMatch (distance : Nat) : Nat → Bytes → Option Bytes
  | 0, history => some history
  | length + 1, history => do
    let byte ← history[distance - 1]?
    copyMatch distance length (byte :: history)

theorem copyMatch_length {distance length : Nat} {history output : Bytes}
    (ok : copyMatch distance length history = some output) :
    output.length = history.length + length := by
  induction length generalizing history with
  | zero => simpa [copyMatch] using congrArg (Option.map List.length) ok.symm
  | succ length ih =>
    simp only [copyMatch] at ok
    cases byte : history[distance - 1]? with
    | none => simp [byte] at ok
    | some b =>
      simp only [byte] at ok
      have := ih ok
      simp only [List.length_cons] at this
      omega

theorem copyMatch_suffix {distance length : Nat} {history output : Bytes}
    (ok : copyMatch distance length history = some output) :
    history <:+ output := by
  induction length generalizing history with
  | zero => cases ok; exact List.suffix_rfl
  | succ n ih =>
    cases eq : history[distance - 1]? with
    | none => simp [copyMatch, eq, Option.bind] at ok
    | some byte =>
      simp [copyMatch, eq, Option.bind] at ok
      exact (List.suffix_cons byte history).trans (ih ok)

/-- A certificate states exactly which original bytes a match represents.
The source byte is selected from the produced already produced at that step. -/
inductive MatchBytes (distance : Nat) : Bytes → Bytes → Prop where
  | nil (history) : MatchBytes distance history []
  | cons {history tail : Bytes} {byte : UInt8}
      (atDistance : history[distance - 1]? = some byte)
      (rest : MatchBytes distance (byte :: history) tail) :
      MatchBytes distance history (byte :: tail)

theorem MatchBytes.copy_exact {distance : Nat} {history bytes : Bytes}
    (agrees : MatchBytes distance history bytes) :
    copyMatch distance bytes.length history = some (bytes.reverse ++ history) := by
  induction agrees with
  | nil => rfl
  | cons atDistance rest ih =>
    simpa [copyMatch, atDistance, List.reverse_cons, List.append_assoc] using ih

/-- The parser's intermediate result after one token and its operands. -/
private inductive Step where
  | done (history : Bytes)
  | more (source : Bytes) (room : Nat) (history : Bytes)

structure Literals where
  count : Nat
  source : Bytes
  matchCode : Nat

def openLiterals (source : Bytes) (room : Nat) : Option Literals :=
  match source with
  | [] => none
  | token :: rest => do
    let (length, tail) ← readLength (LZ4Window.literalCode token).toNat 0 room rest
    if length > tail.length then none else
    some ⟨length, tail, (LZ4Window.matchCode token).toNat⟩

inductive AfterLiterals where
  | done
  | match (source : Bytes) (distance count : Nat)

def closeLiterals (source : Bytes) (room produced total matchCode : Nat)
    (first : Bool) : Option AfterLiterals :=
  match source with
  | [] =>
    if room = 0 && (first || 5 ≤ total) then some .done else none
  | lo :: hi :: more =>
    let distance := lo.toNat + 256 * hi.toNat
    if 12 ≤ room && 0 < distance && distance ≤ 16384 && distance ≤ produced then do
      let (count, after) ← readLength matchCode 4 (room - 5) more
      some (.match after distance count)
    else none
  | [_] => none

theorem openLiterals_bounds {source : Bytes} {room : Nat} {lits : Literals}
    (ok : openLiterals source room = some lits) :
    lits.count ≤ room ∧ lits.count ≤ lits.source.length ∧ lits.matchCode ≤ 15 := by
  cases source with
  | nil => simp [openLiterals] at ok
  | cons token rest =>
    cases read : readLength (LZ4Window.literalCode token).toNat 0 room rest with
    | none => simp [openLiterals, read, Option.bind] at ok
    | some fields =>
      obtain ⟨count, tail⟩ := fields
      have bound := (readLength_bounds read).2.1
      simp only [openLiterals, read, Bind.bind, Option.bind] at ok
      split at ok
      · contradiction
      · rename_i fits
        cases ok
        refine ⟨bound, Nat.le_of_not_gt fits, ?_⟩
        simp [LZ4Window.matchCode]
        omega

theorem openLiterals_suffix {source : Bytes} {room : Nat} {lits : Literals}
    (ok : openLiterals source room = some lits) : lits.source <:+ source := by
  cases source with
  | nil => simp [openLiterals] at ok
  | cons token rest =>
    cases read : readLength (LZ4Window.literalCode token).toNat 0 room rest with
    | none => simp [openLiterals, read, Option.bind] at ok
    | some fields =>
      obtain ⟨_, _⟩ := fields
      simp only [openLiterals, read, Bind.bind, Option.bind] at ok
      split at ok
      · contradiction
      · cases ok
        exact (readLength_suffix read).trans (List.suffix_cons token rest)

theorem closeLiterals_match_bounds {source rest : Bytes} {room produced total code distance count : Nat}
    {first : Bool} (ok : closeLiterals source room produced total code first =
      some (.match rest distance count)) :
    count + 5 ≤ room ∧ 0 < distance ∧ distance ≤ 16384 ∧ distance ≤ produced := by
  cases source with
  | nil => simp [closeLiterals] at ok
  | cons lo next =>
    cases next with
    | nil => simp [closeLiterals] at ok
    | cons hi bytes =>
      simp only [closeLiterals] at ok
      split at ok
      · rename_i limits
        cases read : readLength code 4 (room - 5) bytes with
        | none => simp [read, Option.bind] at ok
        | some fields =>
          obtain ⟨n, tail⟩ := fields
          have bound := (readLength_bounds read).2.1
          simp [read, Option.bind] at ok
          obtain ⟨rfl, rfl, rfl⟩ := ok
          simp at limits
          exact ⟨by omega, limits.1.1.2, limits.1.2, limits.2⟩
      · contradiction

theorem closeLiterals_suffix {source rest : Bytes} {room produced total code distance count : Nat}
    {first : Bool} (ok : closeLiterals source room produced total code first =
      some (.match rest distance count)) : rest <:+ source := by
  cases source with
  | nil => simp [closeLiterals] at ok
  | cons lo next =>
    cases next with
    | nil => simp [closeLiterals] at ok
    | cons hi bytes =>
      simp only [closeLiterals] at ok
      split at ok
      · cases read : readLength code 4 (room - 5) bytes with
        | none => simp [read, Option.bind] at ok
        | some fields =>
          obtain ⟨_, tail⟩ := fields
          simp [read, Option.bind] at ok
          obtain ⟨rfl, _, _⟩ := ok
          exact (readLength_suffix read).trans
            ((List.suffix_cons hi bytes).trans (List.suffix_cons lo (hi :: bytes)))
      · contradiction

private def step (source : Bytes) (room : Nat) (history : Bytes) (first : Bool) : Option Step := do
  let lits ← openLiterals source room
  let produced := (lits.source.take lits.count).reverse ++ history
  let left := room - lits.count
  match ← closeLiterals (lits.source.drop lits.count) left produced.length
    lits.count lits.matchCode first with
  | .done => some (.done produced)
  | .match after distance count =>
    let expanded ← copyMatch distance count produced
    some (.more after (left - count) expanded)

def decodeLoop : Nat → Bytes → Nat → Bytes → Bool → Option Bytes
  | 0, _, _, _, _ => none
  | fuel + 1, wire, room, history, first => do
    match ← step wire room history first with
    | .done output => some output
    | .more tail left produced => decodeLoop fuel tail left produced false

/-- Decode an independent block with the declared output size and sequence
budget. Malformed input returns `none`. The reference stores all produced
bytes so it can describe the semantics independently of ring placement. -/
def decode (wire : Bytes) (size sequenceLimit : Nat) : Option Bytes :=
  if size ≤ 4000000 then (decodeLoop sequenceLimit wire size [] true).map List.reverse else none

theorem decodeLoop_token (fuel : Nat) (wire : Bytes) (room : Nat) (history : Bytes)
    (first : Bool) :
    decodeLoop (fuel + 1) wire room history first = (do
      let lits ← openLiterals wire room
      let left := room - lits.count
      let produced := (lits.source.take lits.count).reverse ++ history
      match ← closeLiterals (lits.source.drop lits.count) left produced.length
        lits.count lits.matchCode first with
      | .done => some produced
      | .match after distance count =>
        let expanded ← copyMatch distance count produced
        decodeLoop fuel after (left - count) expanded false) := by
  cases opened : openLiterals wire room with
  | none => simp [decodeLoop, step, opened, Option.bind]
  | some lits =>
    cases closed : closeLiterals (lits.source.drop lits.count) (room - lits.count)
      (min lits.count lits.source.length + history.length) lits.count lits.matchCode first with
    | none => simp [decodeLoop, step, opened, closed, Option.bind]
    | some tail =>
      cases tail with
      | done => simp [decodeLoop, step, opened, closed, Option.bind]
      | «match» after distance count =>
        cases copied : copyMatch distance count ((lits.source.take lits.count).reverse ++ history) <;>
          simp [decodeLoop, step, opened, closed, copied, Option.bind]

theorem copyMatch_add (distance before after : Nat) (history : Bytes) :
    copyMatch distance (before + after) history =
      (copyMatch distance before history).bind (copyMatch distance after) := by
  induction before generalizing history with
  | zero => simp [copyMatch]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [copyMatch]
    cases history[distance - 1]? <;> simp [Option.bind, ih]

/-- A match plan, independent of the heuristic used to find agrees. The
match length is the number of matched bytes, including the first four. -/
inductive Plan where
  | last (literals : Bytes)
  | next (literals : Bytes) (distance length : Nat) (rest : Plan)

private def header (literals length : Nat) : UInt8 :=
  LZ4Window.token (UInt32.ofNat literals) (UInt32.ofNat length)

private theorem header_codes (literals length : Nat) (hl : literals < 2^32) (hm : length < 2^32) :
    (LZ4Window.literalCode (header literals length)).toNat = min literals 15 ∧
    (LZ4Window.matchCode (header literals length)).toNat = min length 15 := by
  simpa [header, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hm] using
    LZ4Window.token_codes (UInt32.ofNat literals) (UInt32.ofNat length)

/-- Serialization of the encoder's match decisions. -/
def encode : Plan → Bytes
  | .last literals => header literals.length 0 :: (emitLength literals.length ++ literals)
  | .next literals distance length rest =>
    header literals.length (length - 4) :: (emitLength literals.length ++ literals ++
      [UInt8.ofNat distance, UInt8.ofNat (distance / 256)] ++ emitLength (length - 4) ++ encode rest)

def sequences : Plan → Nat
  | .last _ => 1
  | .next _ _ _ rest => sequences rest + 1

/-- The encoder's obligations at each decision. The chosen match must
reproduce bytes from the original input, with the same offsets and tail
restrictions checked by the decoder. -/
inductive Valid : Bytes → Nat → Bool → Plan → Bytes → Prop where
  | last {history literals : Bytes} {first : Bool}
      (tail : first = true ∨ 5 ≤ literals.length) :
      Valid history literals.length first (.last literals) literals
  | next {history literals matched tail : Bytes} {room distance : Nat} {first : Bool} {rest : Plan}
      (window : 0 < distance ∧ distance ≤ 16384 ∧ distance ≤ (literals.reverse ++ history).length)
      (margin : literals.length + 12 ≤ room)
      (length : 4 ≤ matched.length)
      (leavesTail : literals.length + matched.length + 5 ≤ room)
      (agrees : MatchBytes distance (literals.reverse ++ history) matched)
      (after : Valid (matched.reverse ++ literals.reverse ++ history)
        (room - literals.length - matched.length) false rest tail) :
      Valid history room first (.next literals distance matched.length rest) (literals ++ matched ++ tail)

private theorem step_last {history literals : Bytes} {first : Bool}
    (bound : literals.length ≤ 4000000) (tail : first = true ∨ 5 ≤ literals.length) :
    step (encode (.last literals)) literals.length history first =
      some (.done (literals.reverse ++ history)) := by
  have codes := header_codes literals.length 0 (by omega) (by decide)
  simp only [encode, step, openLiterals, codes.1]
  rw [readLength_emit _ _ _ _ (by omega)]
  rcases tail with (rfl | enough)
  · simp [closeLiterals]
  · simp [closeLiterals, enough]

private theorem offset_codes {distance : Nat} (bound : distance ≤ 16384) :
    distance % 256 + 256 * (distance / 256 % 256) = distance := by
  rw [Nat.mod_eq_of_lt (by omega : distance / 256 < 256)]
  exact Nat.mod_add_div distance 256

private theorem step_match {history literals matched : Bytes} {room distance : Nat}
    {first : Bool} {rest : Plan} (bound : room ≤ 4000000)
    (window : 0 < distance ∧ distance ≤ 16384 ∧ distance ≤ (literals.reverse ++ history).length)
    (margin : literals.length + 12 ≤ room) (length : 4 ≤ matched.length)
    (leavesTail : literals.length + matched.length + 5 ≤ room)
    (agrees : MatchBytes distance (literals.reverse ++ history) matched) :
    step (encode (.next literals distance matched.length rest)) room history first =
      some (.more (encode rest) (room - literals.length - matched.length)
        (matched.reverse ++ literals.reverse ++ history)) := by
  have codes := header_codes literals.length (matched.length - 4) (by omega) (by omega)
  simp only [encode, step, openLiterals, codes.1, List.append_assoc]
  rw [readLength_emit _ 0 _ _ (by omega)]
  have headroom : 12 ≤ room - literals.length := by omega
  have count : matched.length - 4 + 4 = matched.length := by omega
  have fits : distance ≤ literals.length + history.length := by simpa using window.2.2
  have litFits : ¬literals.length +
      ((emitLength (matched.length - 4)).length + (encode rest).length + 1 + 1) <
      literals.length := by omega
  simp [Option.bind, closeLiterals, offset_codes window.2.1, headroom, window.1, window.2.1,
    fits, codes.2, litFits]
  rw [readLength_emit _ 4 _ _ (by omega), count]
  simp [agrees.copy_exact]

private theorem decodeLoop_encode {history bytes : Bytes} {room : Nat} {first : Bool} {plan : Plan}
    (valid : Valid history room first plan bytes) (bound : room ≤ 4000000)
    (fuel : Nat) (enough : sequences plan ≤ fuel) :
    decodeLoop fuel (encode plan) room history first = some (bytes.reverse ++ history) := by
  induction valid generalizing fuel with
  | last tail =>
    cases fuel with
    | zero => simp [sequences] at enough
    | succ fuel => simp [decodeLoop, step_last bound tail]
  | @next history literals matched tail room distance first rest window margin length leavesTail
      agrees after ih =>
    cases fuel with
    | zero => simp [sequences] at enough
    | succ fuel =>
      have restEnough : sequences rest ≤ fuel := by simpa [sequences] using enough
      have smaller : room - literals.length - matched.length ≤ 4000000 := by omega
      simp [decodeLoop, step_match bound window margin length leavesTail agrees,
        List.reverse_append, List.append_assoc]
      simpa [List.append_assoc] using ih smaller fuel restEnough

/-- Any match search that describes the original input with valid LZ4
decisions encodes back to that exact input, including overlapping matches. -/
theorem decode_encode {plan : Plan} {bytes : Bytes} {limit : Nat}
    (valid : Valid [] bytes.length true plan bytes)
    (size : bytes.length ≤ 4000000) (budget : sequences plan ≤ limit) :
    decode (encode plan) bytes.length limit = some bytes := by
  simp [decode, size, decodeLoop_encode valid size limit budget]

theorem decode_literal_block (bytes : Bytes) (size : bytes.length ≤ 4000000)
    {limit : Nat} (budget : 0 < limit) :
    decode (encode (.last bytes)) bytes.length limit = some bytes :=
  decode_encode (.last (.inl rfl)) size (by simp [sequences]; omega)

private def Step.Bounded (wire : Bytes) (room : Nat) (history : Bytes) : Step → Prop
  | .done output => output.length = history.length + room
  | .more tail left output =>
    tail.length < wire.length ∧ left < room ∧ output.length + left = history.length + room

private theorem step_bounded {wire history : Bytes} {room : Nat} {first : Bool} {out : Step}
    (ok : step wire room history first = some out) : out.Bounded wire room history := by
  cases wire with
  | nil => simp [step, openLiterals] at ok
  | cons tag rest =>
    cases parsed : readLength (LZ4Window.literalCode tag).toNat 0 room rest with
    | none => simp [step, openLiterals, parsed, Option.bind] at ok
    | some fields =>
      rcases fields with ⟨length, tail⟩
      obtain ⟨_, bound, shorter⟩ := readLength_bounds parsed
      by_cases fits : length ≤ tail.length
      · simp [step, openLiterals, parsed, Nat.not_lt.mpr fits] at ok
        have produced : ((tail.take length).reverse ++ history).length = length + history.length := by
          simp [Nat.min_eq_left fits]
        cases suffix : tail.drop length with
        | nil =>
          simp [closeLiterals, suffix] at ok
          split at ok <;> try contradiction
          rename_i exactSize
          simp [Option.bind] at ok
          subst out
          simp only [Step.Bounded, produced]
          have := exactSize.1
          omega
        | cons lo next =>
          cases next with
          | nil => simp [closeLiterals, suffix] at ok
          | cons hi bytes =>
            simp [closeLiterals, suffix] at ok
            have after := congrArg List.length suffix
            simp only [List.length_drop, List.length_cons] at after
            split at ok <;> try contradiction
            cases size : readLength (LZ4Window.matchCode tag).toNat 4 (room - length - 5) bytes with
            | none => simp [size, Option.bind] at ok
            | some info =>
              rcases info with ⟨count, suffix⟩
              obtain ⟨minMatch, maxMatch, shorterSuffix⟩ := readLength_bounds size
              simp [size, Option.bind] at ok
              cases expanded : copyMatch (lo.toNat + 256 * hi.toNat) count
                  ((tail.take length).reverse ++ history) with
              | none => simp [expanded] at ok
              | some history' =>
                have outputSize := copyMatch_length expanded
                simp [expanded] at ok
                subst out
                simp only [Step.Bounded, List.length_cons, produced] at *
                omega
      · simp [step, openLiterals, parsed, Option.bind, show length > tail.length by omega] at ok

private theorem decodeLoop_length {fuel room : Nat} {wire history output : Bytes} {first : Bool}
    (ok : decodeLoop fuel wire room history first = some output) :
    output.length = history.length + room := by
  induction fuel generalizing wire room history first with
  | zero => simp [decodeLoop] at ok
  | succ fuel ih =>
    cases parsed : step wire room history first with
    | none => simp [decodeLoop, parsed, Option.bind] at ok
    | some state =>
      have bound := step_bounded parsed
      cases state with
      | done bytes =>
        have same : bytes = output := by simpa [decodeLoop, parsed, Option.bind] using ok
        simpa [Step.Bounded, same] using bound
      | more rest left more =>
        have remaining : decodeLoop fuel rest left more false = some output := by
          simpa [decodeLoop, parsed, Option.bind] using ok
        exact (ih remaining).trans bound.2.2

/-- For arbitrary input the total decoder either rejects or produces exactly
the declared number of bytes within the program limit. -/
theorem decode_length {wire output : Bytes} {size limit : Nat}
    (ok : decode wire size limit = some output) : output.length = size ∧ size ≤ 4000000 := by
  unfold decode at ok
  split at ok
  · rename_i bounded
    cases decoded : decodeLoop limit wire size [] true with
    | none => simp [decoded] at ok
    | some bytes =>
      have result : bytes.reverse = output := by simpa [decoded] using ok
      exact ⟨by simpa [← result] using decodeLoop_length decoded, bounded⟩
  · contradiction

end P2MRCompression.LZ4Block
