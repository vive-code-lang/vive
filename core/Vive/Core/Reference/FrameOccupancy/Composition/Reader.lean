-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Composition.Sites
import Vive.Analysis.Reachable

/-! Read a certificate for one entry and its reachable callees. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition
open Check Rules

private def checkSite (p : Checked) (names : List String) (q : CheckedProc)
    (vacancies : Option (VacantSuffix.Certificate q.code plan)) (facts : Nat → Facts) (pc : Nat) (ins : Instr) :
    Result (PLift (Ordinary p names q vacancies facts pc ins)) := do
  let step ← checkAt p names q.decl facts pc (edge vacancies pc ins)
  let row := facts pc
  if arms : dispatchable p names q row pc ins then
    if safe : Ownership.safeAt p.records q.decl row ins then return ⟨step.down,arms,safe⟩
    throw "unsupported ownership transfer"
  throw "joined inputs do not match the worker frames"

private def checkBody (source : Program) (p : Checked) (plan : FlowPlan p)
    (names : List String) (name : String) : Certification.Result (PLift (Covered source p names name)) := do
  match found : p.findProc? name with
  | none => throw ⟨name,none,"missing procedure"⟩
  | some q =>
    if q.decl.nativeLeaf.isSome || q.decl.isMethod || (p.methods.lookup name).isSome then
      throw ⟨name,none,"foreign or dispatched body"⟩
    let vacancies := VacantSuffix.analyze q.code plan.calls
    let checked ← plan.inspect source q "entry requires an origin beyond argument occupancy" (checkSite p names q vacancies)
    return ⟨by
      obtain ⟨rows,body⟩ := checked.down
      refine ⟨q,rows,found,?_⟩
      unfold Rules.Body
      rw [← plan.calls_eq]
      exact body⟩

/-- Direct call targets, including the calls named by a dispatch site. -/
def callees (program : Checked) (name : String) : Result (List String) := do
  let proc ← Machine.findProc program name
  return proc.code.toList.filterMap fun | .step (.call n ..) .. => some n | _ => none

/-- Only the called bodies need to be in the fragment. Resolve direct calls
    as the Reference machine does, leaving other exports unexamined. -/
def certify (source : Program) (program : Checked) (name : String) (hosted : Bool := false) :
    Certification.Result (Certificate source program name hosted) := do
  match walk : Analysis.Reachable.reachableFromRoots [name] (callees program) with
  | .error e => throw ⟨name,none,e⟩
  | .ok names =>
    let plan := FlowPlan.infer program
    let all ← Certification.all (xs := names) (P := fun child => Covered source program names child ∨
        (hosted = true ∧ child ≠ name ∧ Supplied program child = true)) fun child => do
      if leaf : hosted = true ∧ child ≠ name ∧ Supplied program child = true then return ⟨.inr leaf⟩
      let body ← checkBody source program plan names child
      return ⟨.inl body.down⟩
    have included := (Analysis.Reachable.reachableFromRoots_exact walk).2.1 name
    return ⟨names,included.mpr (.root (by simp)),all.down⟩

def certifySupplied (source : Program) (program : Checked) (name : String) :=
  certify source program name true

end Vive.Core.Reference.FrameOccupancy.Composition
