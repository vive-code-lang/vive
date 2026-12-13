-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Procedure

/-! A caller and an implementation can give a place different names.
    Position, access, occupancy and the ordered transfers on both exits
    belong to the shared declaration. -/
namespace ViveProofs.Effects.Package
open Vive.Source

theorem relabel_formals (s : Signature) (rename : String → String) :
    (s.relabel rename).formals = s.formals.map fun f =>
      {f with name := rename f.name, type := f.type.map (Vive.Surface.Frame.mapAnchors · rename)} := by
  simp only [Signature.formals,Signature.relabel]
  induction s.entry with
  | nil => rfl
  | cons f rest ih => cases f <;> simp only [List.map_cons,List.filterMap_cons,ih]

theorem relabel_access (s : Signature) (rename : String → String) :
    (s.relabel rename).formals.map (fun f => (f.live,f.mode,f.brand)) =
      s.formals.map (fun f => (f.live,f.mode,f.brand)) := by
  rw [relabel_formals,List.map_map]
  rfl

theorem relabel_roles {s : Signature} {l : LogicalCall} (decl : s.logical = some l) (rename : String → String) :
    ∃ local_, (s.relabel rename).logical = some local_ ∧
      local_.consumed.names = l.consumed.names.map rename ∧
      local_.success = l.success.map rename ∧
      local_.failure = l.failure.map rename ∧
      local_.defaults? = l.defaults?.map (·.map fun (n,v) => (rename n,v)) ∧
      local_.inputPaths? = l.inputPaths?.map (·.map fun (n,path) => (rename n,path)) := by
  simp only [Signature.relabel,decl,Option.map_some]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A stored declaration presents the resolved types under the declared
    names, even if the implementation chose different vacant slot names. -/
theorem public_frame (d : Declaration) (decl : d.procedure = some p)
    (aliases : d.sourceSlots.isEmpty = false) :
    d.publicLabels.procedure = some {p with
      frame := p.frame.relabel
        (fun n => (Std.HashMap.ofList d.sourceSlots).getD n n)} := by
  simp [Declaration.publicLabels,Declaration.writeFrame,Id.run,decl,aliases]

/-- Native operands use the same qualified labels as named arguments.
    The relabeling preserves access and both ordered exits. -/
theorem c_group_frame (d : Declaration) (decl : d.procedure = some p)
    (c : d.words = "extern" :: "c" :: ws) (groups : p.frame.logical.bind (·.inputPaths?) = some paths)
    (read : d.foreignBinding = .ok b) :
    b.procedure = {p with frame := p.frame.relabel (fun n => (inputLabels p.frame.logical).getD n n)} := by
  simp only [Declaration.foreignBinding,c,decl,groups] at read
  simp [ForeignBinding.readTarget,pure,Except.pure,bind,Except.bind] at read
  split at read <;> cases read
  rfl

end ViveProofs.Effects.Package
