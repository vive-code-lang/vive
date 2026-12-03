-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Expression

namespace Vive.Core.Loops.Lanes

/-- An input in this list forces a nonfinite result at the same precision.
    Division by infinity can produce a finite zero, so only the numerator
    supplies a dependency. -/
def nonfiniteInputs? (precision : IEEE.Precision) : ScalarOp V W → Option (List V)
  | .sqrt p x => if p == precision then some [x] else none
  | .binary p op x y =>
    if p != precision then none else
    match op with
    | .add | .mul => some [x,y]
    | .sub | .div => some [x]
  | .fma p x y z => if p == precision then some [x,y,z] else none
  | _ => none

structure NonfiniteStep where
  result : Nat
  parents : List Nat

def Term.nonfiniteStep? (term : Term) (i : Nat) (precision : IEEE.Precision) :
    Option NonfiniteStep := do
  let .scalar op := term | none
  let inputs ← nonfiniteInputs? precision op
  return ⟨i,inputs.filterMap fun | .term n => some n | _ => none⟩

def Body.nonfiniteSteps (body : Body) (used : Array Bool) (precision : IEEE.Precision) :
    List NonfiniteStep := body.terms.toList.zipIdx.filterMap fun (term,i) =>
  if used[i]! then term.nonfiniteStep? i precision else none

structure NonfiniteFrontier where
  tests : Std.HashSet Nat := {}
  covered : Std.HashSet Nat := {}
  deriving Inhabited

def NonfiniteStep.prepend (s : NonfiniteStep) (later : NonfiniteFrontier) : NonfiniteFrontier :=
  let tests := if s.result ∈ later.covered then later.tests else later.tests.insert s.result
  ⟨tests,s.parents.foldl (·.insert ·) (later.covered.insert s.result)⟩

/-- A used operation needs a replay predicate unless a later predicate already
    covers it through an IEEE dependency. The integer DAG and its uses are kept. -/
def Body.nonfiniteChecks (body : Body) (used : Array Bool) (precision := IEEE.Precision.binary32) :
    Array Bool :=
  let frontier := (body.nonfiniteSteps used precision).foldr NonfiniteStep.prepend {}
  Array.ofFn fun i : Fin body.terms.size => frontier.tests.contains i.val

def Term.binary32 : Term → Bool
  | .scalar (.binary .binary32 ..) => true
  | _ => false

def Term.directInputs (t : Term) (body : Body) (free : Array Bool) : Bool :=
  t.operands.all fun
    | .term i => free[i]? == some true ||
        (t.binary32 && i < free.size && (body.terms[i]?).any Term.binary32)
    | _ => true

/-- A basic binary32 result can directly feed another basic operation.
    Only status-free inputs may pass through word operations and then feed
    arithmetic. Reinterpreted NaN bits could otherwise change its exceptions. -/
def Body.directBinary (body : Body) : Bool :=
  go #[]
where
  go (free : Array Bool) : Bool :=
    if h : free.size < body.terms.size then
      let t := body.terms[free.size]
      let inputs := t.directInputs body free
      (!t.changesFPStatus || (t.binary32 && inputs)) &&
        go (free.push (!t.changesFPStatus && inputs))
    else true
  termination_by body.terms.size - free.size

end Vive.Core.Loops.Lanes
