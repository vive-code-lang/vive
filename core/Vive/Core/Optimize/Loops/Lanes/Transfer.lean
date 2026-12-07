-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Expression

namespace Vive.Core.Loops.Lanes

/-- Upper bounds on lane values discharge comparisons with a constant limit. -/
def Test.acceptsUpper (test : Test) (cap : Nat) : Bool :=
  match test.takeTrue, test.cmp, test.right with
  | true, .le, .literal n => cap ≤ n.toNat
  | true, .lt, .literal n => cap < n.toNat
  | true, .eq, .literal n => cap == 0 && n == 0
  | _, _, _ => false

def Test.fitted (test : Test) (bounds : StoredWord.Bounds) : Bool :=
  test.acceptsUpper (StoredWord.argBound bounds (test.left.boundArg bounds))

/-- Two contiguous fields with the same layout transfer their bytes in iteration order. -/
structure Transfer where
  source : Span
  destination : Span

/-- The fitted physical interval covers its invariant origin and an advancing
    cursor. Constant offsets can also use the space through the end of the field. -/
private def Span.fitsAddend (s : Span) (cursor addend : Value) : Bool :=
  cursor == .input s.cursor && (match addend with
    | .input home => s.base == some ⟨home,1,1⟩
    | .literal n => n.toNat ≤ s.offset + s.layout.bytes
    | _ => false)

private def Transfer.exactSum (t : Transfer) (counter : Nat) (x y : Value) : Bool :=
  let fits := fun a b => (a == .input counter && b == .literal 1) ||
    t.source.fitsAddend a b || t.destination.fitsAddend a b
  fits x y || fits y x

/-- On the selected edge, one operand must be at most their sum. -/
def Test.addends? (test : Test) (body : Body) : Option (Value × Value) := do
  let (lower,result) ← match test.cmp.edge test.takeTrue with
    | .atMost => some (test.left,test.right)
    | .atLeast => some (test.right,test.left)
    | _ => none
  let .term i := result | none
  let .binary .add x y ← body.terms[i]? | none
  guard (lower == x || lower == y)
  return (x,y)

def Test.fittedMap (test : Test) (body : Body) (bounds : StoredWord.Bounds) : Bool :=
  test.fitted bounds || (test.addends? body).any fun (x,y) =>
    StoredWord.argBound bounds (x.boundArg bounds) + StoredWord.argBound bounds (y.boundArg bounds) < UInt64.size

private def Test.fittedTransfer (test : Test) (body : Body) (bounds : StoredWord.Bounds)
    (t : Transfer) (counter : Nat) : Bool :=
  test.fitted bounds || (test.addends? body).any fun (x,y) => t.exactSum counter x y

/-- `compileLap` has resolved copies, established that each span origin
    stays fixed, and certified the unit cursors. Replaying the last fitted
    lap then reconstructs every scalar writeback from the live backing. -/
def Body.transfer? (body : Body) (counter : Nat) (reductions : Array Reduction)
    (bounds : Thunk StoredWord.Bounds) : Option Transfer := do
  let (dst,.term k) ← body.singleStore? | none
  let .read src ← body.terms[k]? | none
  guard (reductions.isEmpty && !body.readsAfterStore && body.reads == #[src] &&
    src.layout == dst.layout && src.contiguous && dst.contiguous)
  guard (!body.terms.any Term.changesFPStatus)
  let transfer := Transfer.mk src dst
  guard (body.tests.all fun test => test.fittedTransfer body bounds.get transfer counter)
  return transfer

end Vive.Core.Loops.Lanes
