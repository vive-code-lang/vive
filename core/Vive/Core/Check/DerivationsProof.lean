-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Derivations
import Vive.Core.Requirements.StructuralProof

namespace Vive.Core.Check.Derivations
open Analysis.Reachable

private abbrev admitted (rs : List Record) (use : ValueUse) :=
  Closed (children (use.step (findDecl? rs Record.name)))

def Valid (rs : List Record) (d : Derivations) : Prop :=
  admitted rs .duplicate d.duplicate ∧ admitted rs .forget d.forget ∧ admitted rs .share d.share

theorem empty (rs : List Record) : Valid rs {} := by
  simp [Valid,admitted,Closed]

private theorem children_ok (step : Ty → Option ParamStep) (t : Ty) (fields : List Ty) :
    children step t = .ok fields ↔ ParamStep.children step t = .ok fields := by
  unfold children
  cases ParamStep.children step t <;> simp [Except.mapError]

private theorem advance (valid : admitted rs use seen)
    (update : Std.HashSet Ty → Derivations)
    (keep : ∀ next, admitted rs use next → Valid rs (update next)) (ty : Ty) :
    let out := (extendFromRoots [ty] (children (use.step (findDecl? rs Record.name))) seen).map update
    out.isOk = (ty.useParams rs use).isSome ∧ ∀ more, out = .ok more → Valid rs more := by
  dsimp only
  have success := extendFromRoots_iff (roots := [ty]) valid
  rw [admits_iff_finite_solution] at success
  simp only [children_ok] at success
  rw [← admits_iff_finite_solution, ← Ty.collectParams_iff] at success
  cases hit : extendFromRoots [ty] (children (use.step (findDecl? rs Record.name))) seen with
  | error e =>
    have h : ¬(ty.useParams rs use).isSome := fun ok => by
      obtain ⟨_,found⟩ := success.mpr ok
      rw [hit] at found; contradiction
    simp [Except.map,Except.isOk,Except.toBool,h]
  | ok next =>
    have h : (ty.useParams rs use).isSome := success.mp ⟨_,hit⟩
    simp only [Except.map,h,Except.ok.injEq]
    exact ⟨rfl,fun _ eq => eq ▸ keep next (extendFromRoots_closed valid hit).1⟩

/-- Extending the cache admits exactly the structural permission of the
    requested type and preserves the same guarantee for the next request. -/
theorem add_correct (valid : Valid rs d) (index : RecordIndex rs) (k : ValueUse) (t : Ty) :
    (d.add index k t).isOk = (t.useParams rs k).isSome ∧
      ∀ more, d.add index k t = .ok more → Valid rs more := by
  simp only [add,index.lookup_eq]
  cases k
  · exact advance valid.1 (fun next => {d with duplicate := next}) (fun _ h => ⟨h,valid.2⟩) t
  · exact advance valid.2.1 (fun next => {d with forget := next}) (fun _ h => ⟨valid.1,h,valid.2.2⟩) t
  · exact advance valid.2.2 (fun next => {d with share := next}) (fun _ h => ⟨valid.1,valid.2.1,h⟩) t

end Vive.Core.Check.Derivations
