-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Grants.Nominal
import ViveProofs.Effects.Package.Grants.Model

/-! Every required numeric definition has its defining scheme's
    key. A decoded module places schemes and ordinary members at
    disjoint names, so a required unit cannot supply a public
    ordinary routine's implementation. -/
namespace ViveProofs.Effects.Package.Grants
open Vive.Surface Vive.Surface.Package
open Inference.Package (archive_scheme)
open Inference.Package.Workers (load_iff entry_iff linked_iff)
open Std (HashMap)
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M}

theorem numeric (cap : Manifest.Captured o pkg ordinary specs docs trace i) (load : RequiredUnits.load i.scope i.localModules i.occupied = .ok req)
    (unit : (p,u) ∈ req.units) (decl : d ∈ u.declarations) :
    ∃ m n, Known i.scope m ∧ d.name.text = key m n ∧ n ∈ m.schemes ∧ n ∉ m.members := by
  obtain ⟨r,mem,external_,path,ok⟩ := ((load_iff ..).mp load).input p u |>.mp unit
  obtain ⟨⟨k,owner⟩,scheme⟩ := (entry_iff ..).mp mem
  rw [cap.exported.1.origin k r.owner owner] at owner
  obtain ⟨j,_,decoded⟩ := cap.dependency owner external_
  obtain ⟨disjoint,_,d',name,checked⟩ := archive_scheme decoded scheme
  rw [←name] at scheme disjoint
  obtain ⟨d'',_,_,one,_,key_,_⟩ := ((linked_iff checked scheme _).mp ok).contract
  simp [one] at decl
  subst d
  exact ⟨r.owner,_,owner,key_,by simp [HashMap.mem_iff_contains,HashMap.contains_eq_isSome_getElem?,scheme],disjoint⟩

theorem source (cap : Manifest.Captured o pkg ordinary specs docs trace i) (run : Preparation.Run i provider retain deps t out)
    (promise : Promise i.scope d.name.text toks) (src : Physical.Present t.inputs p d) (proc : d.value = .function fn) :
    ∃ file ∈ i.units, ∃ u, Preparation.FileRead i t.imported.env deps file (p,u) ∧ d ∈ u.declarations := by
  obtain ⟨u,unit,decl⟩ := authored (data cap) cap.exported.1 run.imported src proc
  rcases Preparation.provenance run.localUnits unit with needed|⟨file,mem,read⟩
  · obtain ⟨m,n,known,eq,_,free⟩ := numeric cap run.required needed decl
    obtain ⟨owner,k,entry,got,hit,_,slot,_⟩ := promise
    obtain ⟨rfl,rfl⟩ := same known got (eq.symm.trans slot)
    rw [HashMap.getElem?_eq_none free] at hit
    cases hit
  exact ⟨file,mem,u,read,decl⟩

end ViveProofs.Effects.Package.Grants
