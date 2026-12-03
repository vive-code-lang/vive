-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Reader

/-! Marked bindings and counted statements within the lexical statement scopes of one invocation. -/
namespace Vive.Compiler.Correspondence.Marked

private inductive Feature where | mark | counted | next deriving BEq

private def occurrences (which : Feature) (st : Surface.Stmt) : Nat :=
  match st with
  | .transfer n => if which == .next && n.text == "continue" then 1 else 0
  | .usingOwner .. => if which == .mark then 1 else 0
  | .branch _ y n =>
    y.attach.foldl (fun t st => t + occurrences which st.val) 0 +
    n.attach.foldl (fun t st => t + occurrences which st.val) 0
  | .count _ _ body =>
    body.attach.foldl (fun t st => t + occurrences which st.val) (if which == .counted then 1 else 0)
  | .loop _ body | .patternBind _ _ _ body | .taskScope _ body =>
    body.attach.foldl (fun t st => t + occurrences which st.val) 0
  | .matchValue _ _ arms =>
    arms.attach.foldl (fun t arm => arm.val.2.2.attach.foldl (fun n st => n + occurrences which st.val) t) 0
  | _ => 0
termination_by sizeOf st
decreasing_by
  all_goals simp_wf
  all_goals have next := Array.sizeOf_lt_of_mem st.property
  all_goals try omega
  obtain ⟨⟨x,y,b⟩,mem⟩ := arm
  have bound := Array.sizeOf_lt_of_mem mem
  simp at bound next ⊢
  omega

private def total (which : Feature) (c : Expression.Source) : Nat := Id.run do
  if c.adapter?.isSome then return 0
  let .function f := c.fn.decl.value | return 0
  let .statements body := f.body | return 0
  return body.foldl (fun total st => total + occurrences which st) 0

def count (c : Expression.Source) := total .mark c

def mayContinue (xs : Array Surface.Stmt) := xs.any (fun st => occurrences .next st > 0)

def hasCount (c : Expression.Source) := total .counted c != 0

private def resourceType (types : Surface.TypeEnv) : Surface.Ty → Bool
  | .result good bad => resourceType types good || resourceType types bad
  | ty => types.isResource ty || types.ownerCount ty > 0

/-- Look at the retained function's parameters, result and expression
sites. A resource in an unrelated imported signature creates no local
ownership obligation. -/
def involves (c : Expression.Source) : Bool :=
  if c.adapter?.isSome || (c.types.resources.isEmpty && c.types.ownerTypes.isEmpty) then false else
    resourceType c.types c.fn.result || c.fn.params.any (resourceType c.types ·.2) ||
    c.fn.exprs.toList.any (fun (_,info) => resourceType c.types info.type)

end Vive.Compiler.Correspondence.Marked
