import Vive.Values.IR

/-! Recognize checked dense permutations and sparse suffix relocation.
    Dense range guards preserve the scalar loop’s partial effects on refusal.
    The sparse procedure reserves its own vacant destinations before moving. -/
namespace Vive.Values.ElementLoop

inductive Kind where
  | exchange (item : Nat)
  | swap (next : Nat)
  deriving Repr

structure Loop where
  kind : Kind
  storage : Nat
  cursor : Nat
  limit : Nat
  finish : Nat
  deriving Repr

/-- Only the named counter and the transferred elements change in these exact
    instruction sequences. Distinct slots exclude scalar-index self aliasing.
    Other entries into the body still execute its original instructions. -/
def select (p : CheckedProc) (pc : Nat) : Option Loop := do
  let .step (.cmp .lt (.reg cursor) (.reg limit)) body finish ← p.code[pc]?
    | none
  guard (body == pc + 1)
  match ← p.code[body]? with
  | .step (.exchange storage (.reg index) item) advance _ =>
    guard (index == cursor && advance == pc + 2)
    let .step (.bin .add dst (.reg src) (.lit amount)) back _ ← p.code[advance]?
      | none
    guard (dst == cursor && src == cursor && amount == 1 && back == pc + 3)
    let .jump head ← p.code[back]? | none
    guard (head == pc && [storage, cursor, limit, item].eraseDups.length == 4)
    return ⟨.exchange item, storage, cursor, limit, finish⟩
  | .step (.bin .add next (.reg src) (.lit amount)) swapAt _ =>
    guard (src == cursor && amount == 1 && swapAt == pc + 2)
    let .step (.swap storage (.reg left) (.reg right)) assign _ ← p.code[swapAt]?
      | none
    guard (left == cursor && right == next && assign == pc + 3)
    let .step (.set dst (.reg value)) back _ ← p.code[assign]? | none
    guard (dst == cursor && value == next && back == pc + 4)
    let .jump head ← p.code[back]? | none
    guard (head == pc && [storage, cursor, limit, next].eraseDups.length == 4)
    return ⟨.swap next, storage, cursor, limit, finish⟩
  | _ => none

/-- A checked reserve followed by a descending sparse relocation. All scratch
    registers are local; neither scalar input changes on either return. -/
structure Gap where
  storage : Nat
  count : Nat
  cut : Nat

def reserveGap? (p : CheckedProc) : Option Gap := do
  let [
    .step (.scap cap cells) 1 _,
    .step (.cmp .le (.reg cut) (.reg cap₁)) 2 11,
    .step (.cmp .le (.reg count) (.reg cap₂)) 10 3,
    .step (.reserve cells₁ (.reg count₁)) 4 11,
    .step (.bin .sub width (.reg count₂) (.reg cap₃)) 5 _,
    .step (.set pos (.reg cap₄)) 6 _,
    .step (.cmp .lt (.reg cut₁) (.reg pos₁)) 7 10,
    .step (.bin .sub pos₂ (.reg pos₃) (.lit 1)) 8 _,
    .step (.bin .add target (.reg pos₄) (.reg width₁)) 9 _,
    .step (.smove cells₂ (.reg pos₅) cells₃ (.reg target₁)) 6 6,
    .ret true, .ret false] := p.code.toList | none
  guard (p.decl.args.length == 3 && p.decl.args.all (·.live))
  guard ([cells, count, cut].all (· < 3) && [cap, width, pos, target].all (· ≥ 3))
  guard ([cells, count, cut, cap, width, pos, target].eraseDups.length == 7)
  guard ([cells₁, cells₂, cells₃].all (· == cells) && [cap₁, cap₂, cap₃, cap₄].all (· == cap))
  guard (count == count₁ && count == count₂ && cut == cut₁ && width == width₁)
  guard ([pos₁, pos₂, pos₃, pos₄, pos₅].all (· == pos) && target == target₁)
  return ⟨cells, count, cut⟩

end Vive.Values.ElementLoop
