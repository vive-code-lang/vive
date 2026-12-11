-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Clone.Points
import Vive.Core.KeyLower.Concrete
import Vive.Core.Result.Lists

/-! In the image passed to the type checker, the first declarations
    are the concrete workers in exactly the order of their instance
    map. The remaining declarations implement structural key operations. -/
namespace ViveProofs.Diagnostics.Clone
open Vive.Core KeyLower

private theorem linked {names : Std.HashSet String} {ds : List Proc} {i : Nat} (hit : ds[i]? = some out)
    (ran : Output g named keyName q inst sym out) :
    ∃ d, (ds.map (fun x => if names.contains x.name then {x with isPrivate := false} else x))[i]? = some d ∧
      Output g named keyName q inst sym d := by
  rw [List.getElem?_map,hit]
  refine ⟨_,rfl,?_⟩
  dsimp only
  split <;> exact ran

def InstanceRows (g : Checked) (image : ConcreteImage) (copies : List Proc) :=
  copies.length = image.named.length ∧ ∀ (i : Nat) inst sym, image.named[i]? = some (inst,sym) →
    ∃ q, g.findProc? inst.name = some q ∧ ∃ out, copies[i]? = some out ∧ Output g image.named image.keyName q inst sym out

theorem image (made : ConcreteImage.build g entry all requests = .ok result) :
    ∃ copies generated, result.program.procs = copies ++ generated ∧ InstanceRows g result copies ∧
      Keys.generate g.records requests result.keyName (helperSymbol entry) = .ok generated := by
  unfold ConcreteImage.build at made
  obtain ⟨copies,run,made⟩ := Result.bind_ok made
  obtain ⟨generated,helpers,made⟩ := Result.bind_ok made
  cases Except.ok.inj made
  refine ⟨_,generated,rfl,⟨?_,?_⟩,helpers⟩
  · simpa only [List.length_map] using Result.mapM_length run
  intro i inst sym hit
  obtain ⟨decl,seen,call⟩ := Result.mapM_target run hit
  obtain ⟨q,found,out⟩ := selected call
  exact ⟨q,found,linked seen out⟩

/-- Each named source instance can be inspected directly in the
    program sent for rechecking, at its instance-map index. -/
theorem named {i : Nat} (made : ConcreteImage.build g entry all requests = .ok result)
    (at_ : result.named[i]? = some (inst,sym)) :
    ∃ q, g.findProc? inst.name = some q ∧ ∃ out, result.program.procs[i]? = some out ∧
      Output g result.named result.keyName q inst sym out := by
  obtain ⟨copies,helpers,decls,pairs,_⟩ := image made
  obtain ⟨q,found,out,copy,src⟩ := pairs.2 _ _ _ at_
  rw [decls,List.getElem?_append_left (List.getElem?_eq_some_iff.mp copy).1]
  exact ⟨q,found,out,copy,src⟩

end ViveProofs.Diagnostics.Clone
