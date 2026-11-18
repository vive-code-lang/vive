import Vive.Core.IR.Program

namespace Vive.Core.WordProducts

structure Pair where
  high : Nat
  low : Nat
  finish : Nat

/-- Both operations use the incoming operands. A branch into the second
    operation can still execute it on its own. -/
def followedBy? (p : CheckedProc) (first : Bin) (dst : Nat) (a b : Arg) (next : Nat) : Option Pair := do
  match first with
  | .mul | .mulHi => pure ()
  | _ => none
  let .step (.bin second other x y) finish _ ← p.code[next]? | none
  let (high, low) ← match first, second with
    | .mulHi, .mul => some (dst, other)
    | .mul, .mulHi => some (other, dst)
    | _, _ => none
  guard (dst != other && x != .reg dst && y != .reg dst)
  guard ((a == x && b == y) || (a == y && b == x))
  return ⟨high, low, finish⟩

end Vive.Core.WordProducts
