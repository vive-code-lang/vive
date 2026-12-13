-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Image

/-! Compare integer requirements by the callers they admit. For each
    representation a literal can exclude it or bound the domain's endpoints. -/
namespace Vive.Compiler.Package.Promises
open Lean Core
open Requirements (IntegerLimit)

structure IntegerNeed where
  ty : Ty
  when? : Option ProcInstance
  limit : IntegerLimit
  deriving DecidableEq, Hashable

namespace IntegerNeed

def read? (j : Json) : Option IntegerNeed := do
  let (goal,when?) ← match j.getObjVal? "when" with
    | .ok app => do pure (← (j.getObjVal? "goal").toOption, some (← (fromJson? app).toOption))
    | .error _ => pure (j,none)
  guard (goal.getObjVal? "integerLimit").isOk
  let .integerLimit ty limit ← (fromJson? (α := Requirements.Predicate) goal).toOption | none
  return ⟨ty,when?,limit⟩

def partition (xs : Array Json) : Json × List IntegerNeed :=
  let (other,limits) := xs.foldl (init := (#[],[])) fun (other,limits) j =>
    match read? j with
    | none => (other.push j,limits)
    | some need => (other,need :: limits)
  (.arr other,limits)

inductive Claim where
  | excluded | width | lower (atMost : Int) | upper (atLeast : Int)

def claims (r : IntRep) : IntegerLimit → List Claim
  | .width => [.width]
  | .unrestricted => [.width,.lower r.lower,.upper r.upper]
  | .operand n => if (IntDomain.full r).contains n then [] else [.excluded]
  | .stored n => if (IntDomain.full r).contains n then [.lower n,.upper n] else [.excluded]

def Claim.implies : Claim → Claim → Bool
  | .excluded, _ | .width, .width => true
  | .lower a, .lower b => a ≤ b
  | .upper a, .upper b => b ≤ a
  | _, _ => false

def reps : List IntRep :=
  ([.u8,.u16,.u32,.u64] : List IR.WordWidth).flatMap fun w => [⟨false,w⟩,⟨true,w⟩]

def applies (old need : IntegerNeed) :=
  old.ty == need.ty && (old.when?.isNone || old.when? == need.when?)

/-- Different stored values can supply the two endpoints. A guarded
    requirement can only justify a demand under the same guard. -/
def covered (old : List IntegerNeed) (need : IntegerNeed) : Bool :=
  let relevant := old.filter (·.applies need)
  reps.all fun r => (claims r need.limit).all fun c =>
    relevant.any fun a => (claims r a.limit).any (·.implies c)

def check (old current : List IntegerNeed) (message : String) : Result _root_.Unit :=
  let known := Std.HashSet.ofList old
  current.forM fun n => do
    unless known.contains n || covered old n do
      throw (message ++ (toJson (Requirements.Predicate.integerLimit n.ty n.limit)).compress)

end IntegerNeed
end Vive.Compiler.Package.Promises
