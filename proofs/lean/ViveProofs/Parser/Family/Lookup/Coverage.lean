-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lookup.Keys

/-! Link the keys handed to table generation with the key function
    used to certify the final image. Named columns use dense indices,
    as established by acceptance of the code header. -/
namespace ViveProofs.Parser.Family
open Vive
open Vive.Surface.Frame.CodeLookup
open Vive.Core.Result (bind_ok)
open Grammar.Lexical (Name)
namespace Lookup
open Vive.Surface.Frame (CodeGroup)
open Codes.Lookup (keysFor Image Valid query)

private theorem Mapped.size (h : Mapped j es rs ks) : ks.length = es.length := by
  induction h <;> simp_all

private theorem Mapped.item {i tag : Nat} {name : String} (h : Mapped j es rs ks) (hit : es[i]? = some (name,tag)) :
    ∃ row bs, rs[i]? = some row ∧ ks[i]? = some (bs,tag) ∧ Cell j row bs := by
  induction h generalizing i with
  | empty => simp at hit
  | next first _ ih =>
    cases i with
    | zero => cases hit; exact ⟨_,_,rfl,rfl,first⟩
    | succ i => exact ih hit

theorem Labels.size (h : Labels d f es ks) : ks.length = es.length := by
  cases f with
  | none => rw [h]; simp
  | some _ => obtain ⟨_,_,_,mapped,_⟩ := h; exact mapped.size

def Numbering (g : CodeGroup) (field : Option String) := field.isSome → CodeColumns.Dense g

theorem numbering_of_header {g : CodeGroup} (ks : Labels d f g.members.toList labels)
    (accepted : Vive.Surface.Frame.CodeColumns.header g d locate = .ok out) : Numbering g f := by
  cases f with
  | none => simp [Numbering]
  | some _ =>
    obtain ⟨_,⟨_,_,schema,_⟩,_⟩ := ks
    exact fun _ => ((CodeColumns.header_iff g schema).mp accepted).2

theorem numbering_of_valid {g : CodeGroup} (group : Codes.Group g (Codes.names (Vive.Surface.Frame.CodeColumns.vocabulary d).body))
    (l : Labels d field g.members.toList ks) (filled : Present d) (ok : Valid t g (keysFor d field)) :
    Numbering g field := by
  cases field with
  | none => simp [Numbering]
  | some f =>
    obtain ⟨_,layout,_⟩ := l
    have names := Members.names (d:=d) group.numbered layout filled
    intro _ i live
    let e := g.members[i]
    have mem : e ∈ g.members.toList := List.getElem_mem (l:=g.members.toList) live
    obtain ⟨_,key,_⟩ := ok.available (name:=e.1) (i:=e.2) group ⟨_,group.numbered,mem⟩
    obtain ⟨_,row,_,_,hit,name,_⟩ := Codes.Lookup.label_iff.mp key
    let ns := g.members.toList.map Prod.fst
    have here : ns[i]? = some e.1 := by simp [ns,e,Array.getElem?_eq_getElem live]
    have there : ns[e.2]? = some e.1 := by
      unfold ns
      rw [names]
      simp only [List.getElem?_map,List.getElem?_drop,Array.getElem?_toList,Nat.add_comm 1 e.2,hit,Option.map,name]
    exact List.getElem?_inj (List.getElem?_eq_some_iff.mp there).1 group.index.legal.keys (there.trans here.symm)

def Aligned (d : Source.Declaration) (field : Option String) (entries : List Codes.Entry) (ks : List Key) :=
  ks.length = entries.length ∧ ∀ {i : Nat} {name : String} {tag : Nat}, entries[i]? = some (name,tag) →
    ∃ bs : Array UInt8, ks[i]? = some (bs,tag) ∧ keysFor d field name tag = some bs.toList

theorem Labels.aligned {g : CodeGroup} (h : Labels d field g.members.toList ks)
    (m : Members d g.members.toList) (filled : Present d) (n : Numbering g field) :
    Aligned d field g.members.toList ks := by
  refine ⟨h.size,?_⟩
  intro i name tag hit
  cases field with
  | none =>
    refine ⟨name.toUTF8.data,?_,rfl⟩
    rw [h,List.getElem?_map,hit]
    rfl
  | some f =>
    obtain ⟨j,layout,field,mapped,_⟩ := h
    obtain ⟨row,bs,point,found,_,raw,cell,literal⟩ := mapped.item hit
    have names := congrArg (·[i]?) (m.names layout filled)
    simp only [List.getElem?_map,hit,point,Option.map,Option.some.injEq] at names
    obtain ⟨live,same⟩ := Array.getElem?_eq_some_iff.mp (by simpa using hit : g.members[i]? = _)
    have id_ := n rfl i live
    rw [same] at id_
    refine ⟨bs,found,Codes.Lookup.label_iff.mpr ⟨j,row,raw,field,?_,names.symm,cell,literal⟩⟩
    change tag = i at id_
    simpa [id_,Nat.add_comm] using point

theorem Aligned.member_iff (a : Aligned d f es ks) :
    (bytes,tag) ∈ ks ↔ ∃ name, (name,tag) ∈ es ∧ keysFor d f name tag = some bytes.toList := by
  constructor
  · intro mem
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    have live := (List.getElem?_eq_some_iff.mp hit).1
    rw [a.1] at live
    let e := es[i]
    obtain ⟨_,found,key⟩ := a.2 (show es[i]? = some (e.1,e.2) from List.getElem?_eq_getElem live)
    obtain ⟨val,ord⟩ := Prod.mk.inj (Option.some.inj (hit.symm.trans found))
    rw [val,ord]
    exact ⟨e.1,List.getElem_mem live,key⟩
  · rintro ⟨_,mem,eq⟩
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨_,found,key⟩ := a.2 hit
    rw [Array.toList_inj.mp (Option.some.inj (eq.symm.trans key))]
    exact List.mem_of_getElem? found

def Serves (t : Image) (ks : List Key) :=
  t.tags.size = ks.length ∧ ∀ k ∈ ks, (query t k.1.toList).map UInt64.toNat = some k.2

theorem Aligned.valid_iff {g : CodeGroup} (a : Aligned d f g.members.toList ks) :
    Valid t g (keysFor d f) ↔ Serves t ks := by
  constructor
  · intro h
    refine ⟨by simpa [a.1] using h.1,?_⟩
    rintro ⟨bytes,tag⟩ mem
    obtain ⟨name,hit,key⟩ := a.member_iff.mp mem
    simpa [key] using h.2 (name,tag) hit
  · intro h
    refine ⟨by simpa [a.1] using h.1,?_⟩
    rintro ⟨_,_⟩ mem
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨_,found,key⟩ := a.2 hit
    rw [key]
    exact h.2 _ (List.mem_of_getElem? found)

theorem Aligned.query_iff {g : CodeGroup} (a : Aligned d f g.members.toList ks)
    (group : Codes.Group g raw) (valid : Valid t g (keysFor d f)) :
    query t input = some v ↔ (input.toArray,v.toNat) ∈ ks := by
  rw [Codes.Lookup.query_iff group valid,a.member_iff]
  constructor
  · rintro ⟨name,key,_,h,mem⟩
    exact ⟨name,(h.unique group.numbered) ▸ mem,key⟩
  · rintro ⟨name,mem,key⟩
    exact ⟨name,key,_,group.numbered,mem⟩

end Lookup

end ViveProofs.Parser.Family
