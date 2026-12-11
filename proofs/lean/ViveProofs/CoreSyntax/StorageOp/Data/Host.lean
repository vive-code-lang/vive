-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Data.Lookup
import ViveProofs.CoreSyntax.StorageOp.Selection
import ViveProofs.CoreSyntax.StorageOp.Args
import ViveProofs.CoreSyntax.StorageOp.Guards
import Vive.Core.IR.FieldLookup.Proof
import Vive.HostView.Resolve

/-! A host accessor selects an ordinal in the declared
    host-view type. The field's declared type determines
    the destination, and the source carries that host type. -/
namespace ViveProofs.CoreSyntax.StorageOp.Data
open Vive.Core
open Check (OperandScope)
open SystemOp (Typed typed_iff)
open Header (bind_iff)

def HostField (rs : List Record) (s : OperandScope) (dst src path : String) (op : Vive.HostView.Op) :=
  ∃ name field r i, path.splitOn "." = [name,field] ∧ First rs Record.name name r ∧ r.isHostView ∧
    Index (r.fields.map Field.name) field i ∧
    Args.two (fun out j => Vive.HostView.Op.field out j name field i)
      (Typed s dst r.fields[i]!.ty) (Typed s src (.host (.record name))) op

theorem host_iff : Vive.HostView.field p s dst src path = .ok op ↔ HostField p.records s dst src path op := by
  unfold Vive.HostView.field
  constructor
  · intro h
    split at h <;> try contradiction
    rename_i name field keys
    obtain ⟨r,find,h⟩ := bind_iff.mp h
    simp only [pure_bind,refused_bind,require] at h
    obtain ⟨yes,h⟩ := h
    split at h <;> try contradiction
    rename_i i ty selected
    rw [Record.fieldType?_empty] at selected
    obtain ⟨_,index,eq⟩ := Option.map_eq_some'.mp selected
    cases eq
    obtain ⟨out,d,h⟩ := bind_iff.mp h
    obtain ⟨j,v,e⟩ := bind_iff.mp h
    exact ⟨name,field,r,i,keys,lookup.mp find,yes,(index_iff ..).mp index,out,j,
      typed_iff.mp d,typed_iff.mp v,Except.ok.inj e⟩
  · rintro ⟨name,field,r,i,keys,find,yes,index,out,j,d,v,rfl⟩
    rw [keys]
    refine bind_iff.mpr ⟨r,lookup.mpr find,?_⟩
    simp only [yes,↓reduceIte,pure_bind,Record.fieldType?_empty,(index_iff ..).mpr index,Option.map_some]
    exact bind_iff.mpr ⟨out,typed_iff.mpr d,bind_iff.mpr ⟨j,typed_iff.mpr v,rfl⟩⟩

theorem HostField.lexical_on (names : NamesOn s ["field",dst,src,path]) (env : NominalNames rs) (read : HostField rs s dst src path op) :
    Place dst ∧ Place src ∧ Member path := by
  obtain ⟨name,field,r,i,keys,hit,yes,tag,_,_,d,v,_⟩ := read
  refine ⟨(names.get _).typed d,(names.get _).typed v,member_iff.mpr ⟨name,field,keys,?_,?_⟩⟩
  · rw [←hit.1]; exact env.name _ hit.member
  · exact label (env.fields r hit.member (env.host r hit.member yes)) tag

theorem HostField.lexical (names : Names s) (env : NominalNames rs) (read : HostField rs s dst src path op) :
    Place dst ∧ Place src ∧ Member path :=
  HostField.lexical_on (names.on _) env read

theorem hostSlice_iff : Vive.HostView.slice s name = .ok (i,elem) ↔ Typed s name (.host (.slice elem)) i := by
  constructor
  · intro ok
    obtain ⟨j,idx,h⟩ := bind_iff.mp ok
    split at h <;> try contradiction
    cases h; exact ⟨idx,by assumption⟩
  · rintro ⟨idx,ty⟩
    refine bind_iff.mpr ⟨i,idx,?_⟩
    rw [ty]; rfl

end ViveProofs.CoreSyntax.StorageOp.Data
