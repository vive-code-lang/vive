import Vive.Core.IR.Program

/-! Observable scalar results of checked, straight-line return edges. -/
namespace Vive.Core.TerminalWords

/-- A terminal path can read stable words, copy them, and return more than one
    result. Substitute through assignments to recover each result at entry. -/
structure Exit where
  ok : Bool
  words : List Arg
  deriving BEq

def replace (dst : Nat) (value operand : Arg) : Arg :=
  if operand == .reg dst then value else operand

private def read (slots : Nat → UInt64) : Arg → UInt64
  | .lit n => n
  | .reg i => slots i

/-- Substituting one return operand through a copy has exactly the effect
    of executing that copy before reading the operand. -/
theorem replace_correct (slots : Nat → UInt64) (dst : Nat) (value operand : Arg) :
    read slots (replace dst value operand) =
      read (fun i => if i = dst then read slots value else slots i) operand := by
  cases operand with
  | lit n => rfl
  | reg i => by_cases h : i = dst <;> simp [replace,read,h]


/-- Scalar semantics of the return tails accepted by this pass. An assignment
    updates its word before executing the continuation at its checked edge. -/
inductive Returns (p : CheckedProc) (observed : Bool → List Nat) :
    Nat → (Nat → UInt64) → Bool → List UInt64 → Prop where
  | ret (edge : p.code[pc]? = some (.ret ok)) :
    Returns p observed pc slots ok ((observed ok).map slots)
  | jump (edge : p.code[pc]? = some (.jump next))
      (rest : Returns p observed next slots ok words) : Returns p observed pc slots ok words
  | copy (edge : p.code[pc]? = some (.step (.set dst value) next no))
      (rest : Returns p observed next (fun i => if i = dst then read slots value else slots i) ok words) :
    Returns p observed pc slots ok words

def Exit.Sound (exit : Exit) (p : CheckedProc) (observed : Bool → List Nat) (pc : Nat) : Prop :=
  ∀ slots, Returns p observed pc slots exit.ok (exit.words.map (read slots))

private def exitAt (p : CheckedProc) (observed : Bool → List Nat) (pc : Nat) :
    Nat → Option {e : Exit // e.Sound p observed pc}
  | 0 => none
  | fuel+1 =>
    match edge : p.code[pc]? with
    | some (.ret ok) =>
      some ⟨⟨ok,(observed ok).map IR.Arg.reg⟩,fun slots => by
        simpa [List.map_map,Function.comp_def,read] using (Returns.ret (slots := slots) (observed := observed) edge)⟩
    | some (.jump next) => do
      let ⟨rest,sound⟩ ← exitAt p observed next fuel
      return ⟨rest,fun slots => .jump edge (sound slots)⟩
    | some (.step (.set dst value) next _) => do
      let ⟨rest,sound⟩ ← exitAt p observed next fuel
      return ⟨{rest with words := rest.words.map (replace dst value)},fun slots => by
        apply Returns.copy edge
        simpa only [List.map_map,Function.comp_def,replace_correct] using
          sound (fun i => if i = dst then read slots value else slots i)⟩
    | _ => none

/-- Describe a return edge in terms of the words at that edge. -/
def describe (p : CheckedProc) (observed : Bool → List Nat) (pc : Nat) : Option Exit :=
  (exitAt p observed pc p.code.size).map Subtype.val

theorem describe_returns {p : CheckedProc} {observed pc exit}
    (found : describe p observed pc = some exit) (slots : Nat → UInt64) :
    Returns p observed pc slots exit.ok (exit.words.map (read slots)) := by
  cases checked : exitAt p observed pc p.code.size with
  | none => simp [describe,checked] at found
  | some e =>
    have same : e.val = exit := by simpa [describe,checked] using found
    subst exit
    exact e.property slots

def Exit.independent (e : Exit) (written : List Nat) : Bool :=
  e.words.all fun a => !written.any fun i => a == .reg i

def summarize (p : CheckedProc) (observed : Bool → List Nat) (written : List Nat)
    (pc : Nat) : Option Exit :=
  (describe p observed pc).filter (·.independent written)

/-- Whenever the compiler summarizes a terminal edge, every machine state
    agreeing outside the skipped writes returns exactly those same words. -/
theorem terminal_returns {p : CheckedProc} {observed written pc exit}
    (selected : summarize p observed written pc = some exit) (before after : Nat → UInt64)
    (agree : ∀ i, i ∉ written → before i = after i) :
    Returns p observed pc after exit.ok (exit.words.map (read before)) := by
  cases checked : exitAt p observed pc p.code.size with
  | none => simp [summarize,describe,checked,Exit.independent] at selected
  | some e =>
    simp [summarize,describe,checked,Exit.independent] at selected
    obtain ⟨rfl,stable⟩ := selected
    have same : e.val.words.map (read before) = e.val.words.map (read after) := by
      apply List.map_congr_left
      intro a member
      cases a with
      | lit _ => rfl
      | reg i => exact agree i (fun written => stable (.reg i) member i written rfl)
    rw [same]
    exact e.property after

end Vive.Core.TerminalWords
