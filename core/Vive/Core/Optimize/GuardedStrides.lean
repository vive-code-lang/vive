import Vive.Core.Optimize.TerminalWords

namespace Vive.Core.GuardedStrides

/-- At the advance instruction, the next lap can change only these three words. -/
structure Plan where
  head : Nat
  back : Nat
  exhausted : Nat
  cursor : Nat
  endpoint : Nat
  remaining : Nat
  stride : Arg
  width : Arg
  bound : Arg
  headStrict : Bool
  endStrict : Bool
  stable : [stride, width, bound].all
    (fun a => a != .reg cursor && a != .reg endpoint && a != .reg remaining) = true

private structure Guard where
  bound : Arg
  strict : Bool
  taken : Nat

/-- Choose the edge on which this slot is below (or equal to) the other
    operand. Reversing a failing comparison changes its strictness. -/
private def below? (p : CheckedProc) (pc slot : Nat) : Option Guard := do
  let .step (.cmp cmp a b) yes no ← p.code[pc]? | none
  let strict ← match cmp with | .lt => some true | .le => some false | .eq => none
  if a == .reg slot then return ⟨b, strict, yes⟩
  guard (b == .reg slot)
  return ⟨a, !strict, no⟩

private def other? (slot : Nat) (a b : Arg) : Option Arg :=
  if a == .reg slot then some b else if b == .reg slot then some a else none

/-- Follow one complete scalar lap from an advance back to itself. Both
    comparisons and the decrement must succeed before the next advance. -/
def at? (p : CheckedProc) (pc : Nat) : Option Plan := do
  let .step (.bin .add cursor a b) next _ ← p.code[pc]? | none
  let stride ← other? cursor a b
  guard (stride != .lit 0)
  let (head, back) := match p.code[next]? with | some (.jump target) => (target, next) | _ => (next, pc)
  let first ← below? p head cursor
  let .step (.bin .add endpoint x y) check _ ← p.code[first.taken]? | none
  let width ← other? cursor x y
  let second ← below? p check endpoint
  guard (second.bound == first.bound)
  let .step (.bin .sub remaining (.reg fromSlot) (.lit one)) test _ ← p.code[second.taken]? | none
  guard (fromSlot == remaining && one == 1)
  let .step (.cmp .eq a b) exhausted again ← p.code[test]? | none
  guard (other? remaining a b == some (.lit 0) && again == pc)
  guard (cursor != endpoint && cursor != remaining && endpoint != remaining)
  if stable : [stride, width, first.bound].all
      (fun a => a != .reg cursor && a != .reg endpoint && a != .reg remaining) = true then
    return ⟨head, back, exhausted, cursor, endpoint, remaining, stride, width, first.bound, first.strict, second.strict, stable⟩
  else none

/-- The inclusive arm owns equal cursors; the strict arm owns the opposite
    edge. Only endpoints may share storage between the two runs. -/
private def compatible (left right : Plan) : Bool :=
  let control := [left.cursor, right.cursor, left.remaining, right.remaining]
  let writes := left.endpoint :: right.endpoint :: control
  !left.headStrict && right.headStrict && decide control.Nodup &&
    !control.contains left.endpoint && !control.contains right.endpoint &&
    [left.stride, right.stride, left.width, right.width].all
      (fun a => writes.all fun i => a != .reg i)

structure Pair where
  left : Plan
  right : Plan
  private valid : compatible left right = true

/-- Either exhausted arm takes a checked terminal path returning the same
    words. Its summary only uses values left untouched by the two runs. -/
def Pair.commonExit (pair : Pair) (p : CheckedProc) (observed : Bool → List Nat) : Option TerminalWords.Exit := do
  let l := pair.left
  let r := pair.right
  let written := [l.cursor, r.cursor, l.remaining, r.remaining, l.endpoint, r.endpoint]
  let exit ← TerminalWords.summarize p observed written l.exhausted
  if l.exhausted != r.exhausted then
    guard ((← TerminalWords.summarize p observed written r.exhausted) == exit)
  return exit

/-- Only paired backedges enter the loop without this test. A side entry
    through either arm continues with that scalar instruction. -/
def pairs (p : CheckedProc) (sites : Array Nat) : Std.HashMap Nat Pair := Id.run do
  let mut candidates := []
  for pc in sites do
    if let some plan := at? p pc then candidates := plan :: candidates
  let mut found := {}
  for left in candidates do
    if !left.headStrict then
      let peer := candidates.find? fun right =>
        right.head == left.head && left.bound == .reg right.cursor && right.bound == .reg left.cursor
      if let some right := peer then
        if ok : compatible left right = true then found := found.insert left.head ⟨left,right,ok⟩
  return found

end Vive.Core.GuardedStrides
