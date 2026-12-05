-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Declared
import Vive.Core.Check.Contract
import Vive.Core.Check.Provenance
import ViveProofs.Packages.Grants

/-! A region grant trusts the declaring module to maintain a live, initialized
    allocation. The checker fixes the owner, field indexes and loan root. -/
namespace ViveProofs.Packages.Grants.Region
open Vive.Core

def WordField (r : Record) (i : Nat) (name : String) : Prop :=
  ∃ h : i < r.fields.length, r.fields[i].name = name ∧ r.fields[i].ty = .word

structure Allocation (d : Proc) (r : Record) (address extent : String) (i j : Nat) : Prop where
  owner : d.args.head!.ty = .named r.name []
  origin : r.origin = d.origin
  hidden : r.isPrivate
  noCopy : r.derives.contains .duplicate = false
  ordinary : r.anchor = none ∧ r.pairedFields = none ∧ r.cases = []
  start : WordField r i address
  size : WordField r j extent
  distinct : i ≠ j

private theorem field (ok : r.fields.findIdx? (fun f => f.name == name && f.ty == .word) = some i) :
    WordField r i name := by
  obtain ⟨bound,pred,_⟩ := List.findIdx?_eq_some_iff_getElem.mp ok
  exact ⟨bound,by simpa using pred⟩

theorem allocation (ok : Foreign.regionFields d records address extent = .ok (i,j)) :
    ∃ r ∈ records, Allocation d r address extent i j := by
  unfold Foreign.regionFields at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i name ty _ r found
  simp only [pure_bind] at ok
  repeat' first | contradiction | split at ok
  rename_i guard ne _ a ha _ b hb
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ok)
  have named : r.name = name := by simpa using List.find?_some found
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',and_assoc] at guard
  obtain ⟨hidden,origin,dup,properties⟩ := guard
  refine ⟨r,List.mem_of_find?_eq_some found,by rw [named,ty],origin,hidden,dup,by simpa using properties,field ha,field hb,?_⟩
  rintro rfl
  obtain ⟨_,first,_⟩ := field ha
  obtain ⟨_,second,_⟩ := field hb
  exact ne (beq_iff_eq.mpr (first.symm.trans second))

theorem Allocation.open_origin (a : Allocation d r address extent i j) (open_ : r.canOpenFrom o) :
    o = some d.origin := by
  simp [Record.canOpenFrom,a.hidden,a.origin] at open_
  exact open_.2

structure Frame (d : Proc) (owner view : Slot) : Prop where
  args : d.args = [owner,view]
  mode : d.foreignMode = .noescape
  direct : d.cCall? = none
  edit : owner.methodMode = .edit
  retained : owner.live ∧ d.liveOnExit true owner ∧ d.liveOnExit false owner
  bytes : view.ty = .mutbytes
  fresh : view.live = false ∧ d.liveOnExit true view ∧ d.liveOnExit false view = false
  root : view.exactRoot? = some owner.name

def Contract (d : Proc) (r : Record) (address extent : String) : Prop :=
  ∃ owner view i j, Frame (Admission.contract d) owner view ∧ Allocation (Admission.contract d) r address extent i j

theorem admitted (ok : Foreign.checkRegion d records address extent = .ok ()) :
    d.callback = none ∧ ∃ r ∈ records, Contract d r address extent := by
  unfold Foreign.checkRegion at ok
  split at ok <;> try contradiction
  rename_i owner view args
  split at ok <;> try contradiction
  rename_i h
  simp only [Bool.and_eq_true,beq_iff_eq,and_assoc,Option.isNone_iff_eq_none] at h
  obtain ⟨cb,abi,mode,edit,yes,no,bytes,fresh,root⟩ := h
  have noEscape : d.foreignMode = .noescape := by
    cases t : d.foreignMode <;> rw [t] at mode <;> first | rfl | contradiction
  have editing : owner.methodMode = .edit := by
    cases t : owner.methodMode <;> rw [t] at edit <;> first | rfl | contradiction
  have live : owner.live := by
    cases l : owner.live <;> simp [Slot.methodMode,l] at editing ⊢
  simp only [Proc.isFreshSuccessResult,Bool.and_eq_true,Bool.not_eq_true',and_assoc] at fresh
  simp only [pure_bind] at ok
  obtain ⟨⟨i,j⟩,fields,_⟩ := Result.bind_ok ok
  change Foreign.regionFields (Admission.contract d) records address extent = .ok (i,j) at fields
  obtain ⟨r,mem,layout⟩ := allocation fields
  exact ⟨cb,r,mem,owner,view,i,j,⟨args,noEscape,abi,editing,⟨live,yes,no⟩,bytes,fresh,root⟩,layout⟩

private theorem declaration (ok : Check.checkDecl p d mode = .ok ())
    (leaf : d.nativeLeaf = some (.region address extent)) :
    Foreign.checkRegion d p.records address extent = .ok () := by
  unfold Check.checkDecl at ok
  simp only [leaf,Bool.false_eq_true,if_true,if_false,pure_bind] at ok
  repeat' obtain ⟨_,header,ok⟩ := Result.bind_ok ok
  simpa only [Foreign.checkInstruction,leaf] using header

theorem checked (ok : check p = .ok image) (entry : q ∈ image.procs)
    (leaf : q.decl.nativeLeaf = some (.region address extent)) :
    ∃ r ∈ image.records, Contract q.decl r address extent := by
  obtain ⟨o,source⟩ := check_bodies ok
  obtain ⟨d,mem,eq⟩ := source.contract entry
  have provider : q.decl.nativeLeaf = d.nativeLeaf := by
    unfold Admission.declaredContract at eq
    split at eq <;> have same := congrArg Proc.nativeLeaf eq <;> exact same
  have selected := provider.symm.trans leaf
  have decl := (Check.local_decl (Check.declaration_local source.declarations mem)).1
  obtain ⟨_,r,record,frame⟩ := admitted (declaration decl selected)
  refine ⟨r,(check_records ok).mem_iff.mpr ?_,?_⟩
  · rw [←source.records]
    exact record
  · simp only [Admission.declaredContract,selected,Option.isSome_some,Bool.true_or,if_true] at eq
    unfold Contract
    rw [eq]
    exact frame

theorem authorized (allow : Exports.Authorized p trusted) (entry : q ∈ p.procs)
    (leaf : q.decl.nativeLeaf = some (.region address extent)) :
    ("region:" ++ q.decl.origin) ∈ trusted ∧
      ∀ r a, Storage.Owns p.records (Storage.slots q) r a → r.origin ∈ trusted :=
  ⟨by simpa only [Exports.LeafGrants,leaf] using allow.leaves q entry, fun _ _ => Storage.trusted allow.storage entry⟩

theorem disposer (allow : Exports.Authorized p trusted) (entry : q ∈ p.procs)
    (record : r ∈ p.records) (frame : Contract q.decl r address extent) (hook : r.disposer = some sym) :
    q.decl.origin ∈ trusted := by
  obtain ⟨owner,view,_,_,args,layout⟩ := frame
  have ty : owner.ty = .named r.name [] := by simpa [args.args] using layout.owner
  have slot : owner ∈ q.decl.slots := by
    have eq : q.decl.args = [owner,view] := args.args
    simp [Proc.slots,eq]
  have own : Storage.Owns p.records (Storage.slots q) r (.dispose sym) :=
    ⟨record,by simp [StorageProvider.ofRecord,hook],.named r.name [],
      .root (List.mem_map.mpr ⟨owner,slot,ty⟩),rfl⟩
  have same : r.origin = q.decl.origin := layout.origin
  rw [←same]
  exact Storage.trusted allow.storage entry own

end ViveProofs.Packages.Grants.Region
