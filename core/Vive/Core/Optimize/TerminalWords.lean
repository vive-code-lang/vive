import Vive.Core.IR.Program

/-! Observable scalar results of checked, straight-line return edges. -/
namespace Vive.Core.TerminalWords

/-- A terminal path can read stable words, copy them, and return more than one
    result. Substitute through assignments to recover each result at entry. -/
structure Exit where
  ok : Bool
  words : List Arg
  deriving BEq

private def read (slots : Nat → UInt64) : Arg → UInt64
  | .lit n => n
  | .reg i => slots i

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

private inductive Sources where
  | entry
  | copy (dst : Nat) (value : Arg) (rest : Sources)

private def original (src : Sources) (i : Nat) : Arg :=
  match src with
  | .entry => .reg i
  | .copy dst value rest =>
    if i != dst then original rest i
    else match value with | .reg j => original rest j | _ => value

private abbrev frame (src : Sources) (slots : Nat → UInt64) := read slots ∘ original src

/-- Walk once to the return and trace each observed word back through
    its copies in reverse order. Both traversals use constant stack. -/
private def exitAt (p : CheckedProc) (observed : Bool → List Nat) {start : Nat} (fuel pc : Nat)
    (src : Sources) (through : ∀ {slots ok words}, Returns p observed pc (frame src slots) ok words →
      Returns p observed start slots ok words) : Option {e : Exit // e.Sound p observed start} :=
  match fuel with
  | 0 => none
  | fuel+1 =>
    match edge : p.code[pc]? with
    | some (.ret ok) =>
      some ⟨⟨ok,(observed ok).map (original src)⟩,fun slots => by
        apply through
        rw [List.map_map]
        exact .ret edge⟩
    | some (.jump next) => exitAt p observed fuel next src fun h => through (.jump edge h)
    | some (.step (.set dst value) next _) =>
      exitAt p observed fuel next (.copy dst value src) fun h => by
        apply through
        apply Returns.copy edge
        refine Eq.mp ?_ h
        congr 1
        funext i
        cases value <;> by_cases hit : i = dst <;> simp [frame,original,hit,read]
    | _ => none

/-- Describe a return edge in terms of the words at that edge. -/
def describe (p : CheckedProc) (observed : Bool → List Nat) (pc : Nat) : Option Exit :=
  (exitAt p observed (start := pc) p.code.size pc .entry fun h => h).map Subtype.val

theorem describe_returns {p : CheckedProc} {observed pc exit}
    (found : describe p observed pc = some exit) (slots : Nat → UInt64) :
    Returns p observed pc slots exit.ok (exit.words.map (read slots)) := by
  obtain ⟨e,_,rfl⟩ := Option.map_eq_some.mp found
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
  obtain ⟨found,stable⟩ := Option.filter_eq_some.mp selected
  simp [Exit.independent] at stable
  have same : exit.words.map (read before) = exit.words.map (read after) := by
    apply List.map_congr_left
    intro a member
    cases a with
    | lit _ => rfl
    | reg i => exact agree i (fun written => stable (.reg i) member i written rfl)
  rw [same]
  exact describe_returns found after

end Vive.Core.TerminalWords
