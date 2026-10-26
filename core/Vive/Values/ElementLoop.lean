import Vive.Values.IR

/-! Recognize two adjacent-element permutations. The source stays an ordinary
    checked loop; a native range guard selects bulk movement or the original
    instructions, including their partial effects on refusal. -/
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

end Vive.Values.ElementLoop
