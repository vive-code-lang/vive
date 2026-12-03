-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Grants.Required
import ViveProofs.Effects.Package.Grants.Frames

/-! Every linked function occupying a public symbol comes from a
    declaration in the owning module's source files. The four-part
    private key, required numeric units, and synthesized frame
    adapters all have distinct identities. -/
namespace ViveProofs.Effects.Package.Grants
open Vive.Surface Vive.Surface.Package
open Claims (Claim Issued Procedure Context Symbol)
open Symbols (Simple)
open ViveProofs.Parser.Declarations (namesOf)
open Std (HashMap)
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M}

private theorem origin (input_ : linkDeclaration v d = .ok r) (proc : Procedure r) :
    (Procedure d ∨ d.name.text ∈ v.owner.members) ∧ d.name.text ∈ namesOf d ∧ v.resolve d.name = .ok r.name := by
  rcases Claims.original_function input_ proc with ⟨fn,form⟩|⟨ps,xs,form⟩
  · exact ⟨.inl ⟨fn,form⟩,by simp [namesOf,Vive.Surface.Parser.entries,form],(Claims.callable input_ form).1⟩
  obtain ⟨h,hit,linked_⟩ := Implementation.implements form input_
  exact ⟨.inr (by simp [HashMap.mem_iff_contains,HashMap.contains_eq_isSome_getElem?,hit]),
    by simp [namesOf,Vive.Surface.Parser.entries,form],linked_.name⟩

def Authored (i : Inputs) (env : TypeEnv) (deps : Frame.Callables) (owner : Interface) (n : String) (p : String) (d : Decl) :=
  ∃ file src, file.disk = p ∧ Issued i env deps ⟨owner,file,src⟩ d ∧ src.name.text = n ∧ Prototypes.keep owner src

theorem raw (cap : Manifest.Captured o pkg ordinary specs docs trace i) (run : Preparation.Run i provider retain deps t out)
    (loc : Known i.scope m) {n : String} (lookup : m.members[n]? = some hdr) (pub : hdr.public)
    (at_ : Physical.Present t.inputs p d) (proc : Procedure d) (phys : d.name.text = key m n) :
    Authored i t.imported.env deps m n p d := by
  have actual : Promise i.scope d.name.text hdr.effects := phys.symm ▸ Promise.here loc lookup pub
  obtain ⟨file,member,u,⟨disk,parsed,owner,fs,seen,slot,scope_,unit⟩,hit⟩ := source cap run actual at_ proc.choose_spec
  obtain ⟨original,source_,read⟩ := (Implementation.declarations unit).mem_right hit
  let rows := fs.imports parsed t.imported.env deps
  rcases Array.mem_append.mp source_ with local_ | extra
  · obtain ⟨entered,kept⟩ := Prototypes.mem_body.mp local_
    obtain ⟨kind,name,resolve⟩ := origin read proc
    obtain ⟨belongs,_,_,canonical⟩ := cap.lexical.owners _ member _ slot
    have known := cap.exported.2.1.loaded _ belongs
    have simple := cap.lexical.labels _ member _ seen _ entered _ name
    have sym := Claims.symbol (Claims.call_names owner file.disk rows {}) canonical simple source_ kind resolve
    rcases sym with shared|private_
    · obtain ⟨rfl,rfl⟩ := same known loc (shared.symm.trans phys)
      exact ⟨file,original,disk.symm,⟨member,slot,parsed,fs,seen,entered,scope_,read⟩,rfl,kept⟩
    · exact (unit_symbol_apart _ _ _ _ _ _ (private_.symm.trans phys)).elim
  obtain ⟨x,found,rfl⟩ := Array.mem_map.mp extra
  obtain ⟨fn,_,_,val,_⟩ := Claims.frame_imports x found
  exact (unit_symbol_apart _ _ _ _ _ _ ((frame found ⟨fn,val⟩ read).symm.trans phys)).elim

end ViveProofs.Effects.Package.Grants
