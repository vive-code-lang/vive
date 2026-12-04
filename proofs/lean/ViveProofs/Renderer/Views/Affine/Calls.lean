-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Affine.State
import ViveProofs.Renderer.Views.Mapping.Kernel

/-! Replay a helper call inside the affine traversal. Protected
    callers retain their preheader values and their inferred forms
    at all positions outside the addressed parameters. -/
namespace ViveProofs.Renderer.Views.Affine
open Vive C.Views C.Views.Affine C.Views.Program
variable {s : Slots} {m : Heap} {i : Nat}

private theorem restored (rs : List Call.Route) (ok : ¬C.Views.Affine.written rs i) :
    (Call.restore s child rs)[i]? = s[i]? := by
  have no : rs.zipIdx.find? (fun (r,_) => r.slot == i && r.writes) = none := by
    cases hit : rs.zipIdx.find? (fun (r,_) => r.slot == i && r.writes)
    · rfl
    · rename_i pair
      obtain ⟨r,n⟩ := pair
      have pred := List.find?_some hit
      have mem := List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hit)
      exact (ok (List.any_eq_true.mpr ⟨r,List.mem_of_getElem? mem,by simpa [Bool.and_comm] using pred⟩)).elim
  by_cases live : i<s.size
  · simp [Call.restore,live,no]
  · rw [Array.getElem?_eq_none (by simp only [Call.restore,Array.size_ofFn]; omega), Array.getElem?_eq_none (by omega)]

theorem returned {c : Child find w site} (sen : (c.run s m).result = some f) (ok : ¬C.Views.Affine.written c.routes i) :
    f.slots[i]? = s[i]? := by
  unfold Child.run at sen
  split at sen
  · contradiction
  · obtain ⟨⟨status,out⟩,_,rfl⟩ := Option.map_eq_some'.mp sen
    exact restored _ ok

theorem returnedKeys {c : Child find w site} (sen : (c.run s m).result = some f) (ok : allowed g w.vars c.routes) :
    Stable g w.vars s f.slots := by
  intro key mem
  have cond_ := ok key mem
  cases eq : key.home w.vars <;> simp [eq] at cond_
  exact key_get eq (returned sen (by simp [cond_]))

theorem returnedForms {c : Child find w site} (sen : (c.run s m).result = some f) (env_ : Holds env base s k) :
    Holds (forget c.routes env) base f.slots k := by
  intro i form pos
  unfold forget at pos
  split at pos
  · contradiction
  · rename_i free
    simpa only [readWord,returned sen free] using env_ _ _ pos

def toFrame (w : Worker) (ks : List Saved) (value : Option Frame) := value.elim Next.undefined fun f => Next.go w f ks

theorem invoke (child : Child find w site) (row : w.fetch l = some (.call site)) :
    Passage find Packed.portable (child.run s m).steps (.go w ⟨l,s,m⟩ ks) (toFrame w ks (child.run s m).result) := by
  have known := child.kernel.linked
  have entry := Mapping.enter_target (s:=s) (m:=m) (ks:=ks) (k:=child.target) row child.ready known child.binds
  have local_ : ClosedAt find w l := by
    intro site hit
    cases Block.call.inj (Option.some.inj (row.symm.trans hit))
    simp [known]
  cases h : child.target.load w.vars s <;> simp only [Child.run,h,C.Views.Mapping.Timed.invalid]
  · refine .step local_ ?_
    rw [entry,h]
    exact .done
  · rename_i arg
    refine .step local_ ?_
    rw [entry,h]
    have path := Mapping.path (heap:=m) (cs:=Mapping.pushing w s child.target site::ks) child.kernel.route arg
    change Passage find _ _ _ (Mapping.returning (child.kernel.code.apply child.target.worker.vars arg).result m _) at path
    cases e : (child.kernel.code.apply child.target.worker.vars arg).result <;> rw [e] at path
    · exact path
    · rename_i pair; obtain ⟨ok,out⟩ := pair; exact path

end ViveProofs.Renderer.Views.Affine
