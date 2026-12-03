-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Implementation.Checked
import ViveProofs.Effects.Package.Headers

/-! The existing physical-member fold visits every declaration
    listed by an acquired interface. Its successful completion
    gives the final environment signature and the exact resolved
    nominal types, modes and parent origins of the logical member. -/

namespace ViveProofs.Inference.Package.Implementation

open Vive.Surface

open Vive.Surface.Package
open ViveProofs.Effects.Package (Known)
open Vive.Core.Result (bind_ok)
open Std (HashMap)

private theorem each {step : α → β → Result α} {xs : List β} (ok : xs.foldlM step init = .ok out) (mem : x ∈ xs) :
    ∃ before after, step before x = .ok after := by
  induction xs generalizing init with
  | nil => cases mem
  | cons a xs ih =>
    obtain ⟨mid,first,rest⟩ := bind_ok ok
    rcases List.mem_cons.mp mem with rfl|prev
    · exact ⟨init,mid,first⟩
    · exact ih rest prev

theorem visited (ok : PhysicalMembers.load shared env s = .ok out) (mod : Known s m) (order : n ∈ m.order) :
    ∃ x y, PhysicalMembers.add shared env m x n = .ok y := by
  rw [PhysicalMembers.load,HashMap.foldM_eq_foldlM_toList] at ok
  obtain ⟨_,_,part⟩ := each ok (HashMap.mem_toList_iff_getElem?_eq_some.mpr mod)
  change m.order.foldlM (PhysicalMembers.add shared env m) _ = .ok _ at part
  rw [←Array.foldlM_toList] at part
  exact each part (Array.mem_toList.mpr order)

abbrev key (m : Interface) (n : String) := memberName m.package m.name n

def loans (env : TypeEnv) (key : String) := env.residentInputs.getD key #[]

theorem materialized (ok : PhysicalMembers.load shared env s = .ok out)
    (mod : Known s m) (order : n ∈ m.order) (hit : m.members[n]? = some f) (hdr : shared[key m n]? = some sig) :
    ∃ actual, env.signatures[key m n]? = some actual ∧ Matches f sig actual (loans env (key m n)) := by
  obtain ⟨_,_,seen⟩ := visited ok mod order
  unfold PhysicalMembers.add at seen
  obtain ⟨⟨⟩,pass,_⟩ := bind_ok seen
  change Member.checkImplementation m.members[n]! _ shared[key m n]! env.signatures[key m n]? (loans env (key m n)) = .ok () at pass
  simp only [HashMap.getElem!_eq_getD_default,HashMap.getD_eq_getD_getElem?,hit,hdr,Option.getD_some] at pass
  exact implementation_iff.mp pass

structure Agreement (s : Scope) (m : Interface) (f : Member) (logical physical : FunctionType)
    (loans : Array ResidentInput) : Prop where
  header : Effects.Package.Headers.Header s m f logical
  matched : Matches f logical physical loans

theorem Agreement.arity (h : Agreement s m f logical physical ls) : physical.params.size = f.params.size :=
  h.matched.types.inputs.1.symm.trans h.header.parameters.1.symm

theorem Agreement.result (h : Agreement s m f logical physical ls) : s.resolveTy m f.result = .ok physical.result :=
  h.matched.types.result.symm ▸ h.header.result

theorem Agreement.parameter {i : Nat} (h : Agreement s m f logical physical ls) (src : f.params[i]? = some p) :
    ∃ name ty, s.resolveTy m p.type.get! p.mode = .ok ty ∧ physical.params[i]? = some (name,ty) ∧
      physical.modes[i]? = some p.mode := by
  obtain ⟨ty,inp,mode,val⟩ := h.header.parameter src
  obtain ⟨name,found⟩ := h.matched.types.atPosition inp
  exact ⟨name,ty,val,found,by rwa [h.matched.types.modes]⟩

theorem Agreement.parent {parent : Token} {i : Nat} (h : Agreement s m f logical physical ls)
    (at_ : f.params[i]? = some p) (origin : p.origin = some parent) :
    ∃ loan ∈ ls, loan.residentInput = i ∧ ∃ q, f.params[loan.parentInput]? = some q ∧ q.name.text = parent.text :=
  h.matched.positions.origin at_ origin

def Table (s : Scope) (shared final : TypeEnv) :=
  ∀ m, Known s m → ∀ (n : String) f, m.members[n]? = some f →
    ∃ logical physical, shared.signatures[key m n]? = some logical ∧ final.signatures[key m n]? = some physical ∧
      Agreement s m f logical physical (loans final (key m n))

open ViveProofs.Effects.Package

variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M}

theorem prepared_table (cap : Manifest.Captured o pkg ordinary specs docs trace i)
    (run : Preparation.Run i provider retain deps stages out) : Table i.scope stages.imported.env stages.checked.env := by
  intro m mod n f src
  have order := (Effects.Package.Headers.acquired cap mod n).mpr (by
    simp [HashMap.mem_iff_contains,HashMap.contains_eq_isSome_getElem?,src])
  obtain ⟨sig,header,registered⟩ := Effects.Package.Headers.installed cap run.imported m mod n f src
  obtain ⟨act,lookup_,valid⟩ := materialized run.physical mod order src registered
  exact ⟨sig,act,registered,lookup_,header,valid⟩

/-- Every member of the acquired scope has its declared positional
    contract in the final type environment used to lay out the ABI. -/
theorem input_contracts (read : Manifest.runtime.Returns (inputFiles dir pkg ordinary specs docs choices overlay) inputs)
    (ok : prepare inputs provider retain deps = .ok out) :
    ∃ t, Preparation.Run inputs provider retain deps t out ∧ Table inputs.scope t.imported.env t.checked.env := by
  obtain ⟨_,_,capture⟩ := Manifest.input_files read
  obtain ⟨t,run⟩ := Preparation.stages ok
  exact ⟨t,run,prepared_table capture run⟩

end ViveProofs.Inference.Package.Implementation
