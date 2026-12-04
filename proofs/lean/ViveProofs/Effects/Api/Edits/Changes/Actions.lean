-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Api.Edits.Changes.Values

/-! The authored header determines its action on a source
    route under the common namespace. A terminal supplies
    its written signature. An alias supplies a key and labels. -/
namespace ViveProofs.Effects.Api.Edits.Changes
open Vive.Surface
open Link
open ViveProofs.Surface.Rewrite (Paired)

def action (g : ModuleGraph) (u : UnitSource) (a : Head) :=
  match a.alias with
  | some (dest,bs) => Routes.Action.alias (Directory.address g u false dest) bs
  | none => .direct (signature g u a)

private theorem replay (g u f) : Routes.action g u f = action g u (head f) := by
  unfold Routes.action action head
  cases f.body <;> rfl

theorem Edit.action (e : Edit g h) (m : UnitChange u v) (info : head x = head y) :
    Routes.action g u x = Routes.action h v y := by
  rw [replay,replay,info]
  unfold Changes.action
  rw [e.address m,e.signature m]

theorem Edit.item (e : Edit g h) (at_ : Routes.Item g n a) : Routes.Item h n a := by
  obtain ⟨u,unit,d,row,f,kind,rfl,rfl⟩ := at_
  obtain ⟨v,mem,scope⟩ := e.units.mem_left unit
  obtain ⟨next,sub,decl⟩ := scope.decls.mem_left row
  obtain ⟨y,val,hdr⟩ := decl.function kind
  refine ⟨v,mem,next,sub,y,val,?_,(e.action scope hdr).symm⟩
  unfold Link.key
  rw [e.root,scope.name,decl.name]

theorem Edit.exported (e : Edit g h) (at_ : Routes.Exported g n) : Routes.Exported h n := by
  obtain ⟨u,d,f,seen,rfl⟩ := at_
  obtain ⟨v,mem,scope⟩ := e.units.mem_left seen.unit
  obtain ⟨next,sub,decl⟩ := scope.decls.mem_left seen.member
  obtain ⟨y,val,hdr⟩ := decl.function seen.value
  have count := congrArg (fun h : Head => h.binders.length) hdr
  simp only [head,List.length_map,Array.length_toList] at count
  refine ⟨v,next,y,⟨mem,by rw [←scope.name,seen.root,e.root],sub,decl.visible ▸ seen.visible,val,?_⟩,decl.name.symm⟩
  simpa only [Array.isEmpty,←count] using seen.concrete

theorem Edit.routes (e : Edit g h) (n) : Routes.Retains g h n := fun _ _ _ item => e.item item

end ViveProofs.Effects.Api.Edits.Changes
