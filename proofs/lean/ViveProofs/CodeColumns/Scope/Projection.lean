-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CodeColumns.Projection
import ViveProofs.CodeColumns.Scope.Spelling
import ViveProofs.CodeColumns.Scope.Qualification

namespace ViveProofs.CodeColumns

open Vive.Surface.Frame
open Vive.Surface (Token)

open Vive.Surface.Frame.CodeColumns
open Vive.Source (Declaration Line)
open Vive.Core.IR (WordWidth)
open Grammar.Lexical (Name)
open Vive.Core.Result (bind_ok)

namespace Scope

private theorem assign_eq (x : Assign s a) (y : Assign s b) : a = b :=
  Except.ok.inj (((field_iff (site:=(default : Line))).mpr x).symm.trans (field_iff.mpr y))

private theorem shape_at {header : Column} {i : Nat} (h : Shape f layout fields) (entry : layout[i]? = some col)
    (typed : CodeColumns.Field f col header) : fields[i]? = some header := by
  induction h generalizing i with
  | nil => simp at entry
  | field valid _ ih =>
    cases i with
    | succ k => apply ih entry
    | zero =>
      cases Option.some.inj entry
      have eq := ((CodeColumns.field_iff f default _).mpr valid).symm.trans ((CodeColumns.field_iff ..).mpr typed)
      rw [Except.ok.inj eq]
      rfl

/-- The normalized header names the same column at the same rank.
    All rows stay at their original locations. -/
theorem header {j : Nat} (h : Schema (filled d) layout) (pos : layout[j]? = some (named k w f mask)) (col : Name k) (family : Name f)
    (ok : qualify d locate = .ok result) :
    ∃ fields, Schema result (fields.map Prod.fst) ∧ result.header = (filled d).header ∧
      result.body.size = (expandMembers d.body).size ∧ fields[j]? = some (ordinary k w,some (f,mask)) ∧
      ∀ i src, (filled d).body[i+1]? = some src → ∃ next, result.body[i+1]? = some next ∧ Row fields src next := by
  have uses : layout.any (·.contains '<') := List.any_eq_true.mpr ⟨_,List.mem_of_getElem? pos,angle ..⟩
  obtain ⟨fields,ys,names,rows,rfl⟩ := (qualify_iff h uses).mp ok
  obtain ⟨_,at_,a⟩ := names.get pos
  rw [assign_eq a (normalized col family mask)] at at_
  have use_ : (fields.map Prod.fst)[j]? = some (ordinary k w) := by simp [at_]
  have count : ys.length + 1 = (filled d).body.size := by
    obtain ⟨_,_,first,_⟩ := h
    have low := (Array.getElem?_eq_some_iff.mp first).1
    rw [rows.length]
    simp only [List.length_drop,Array.length_toList]
    exact Nat.sub_add_cancel low
  refine ⟨fields,⟨h.1,line (filled d).body[0]! ("columns" :: fields.map Prod.fst),by simp,rfl,List.any_eq_true.mpr ⟨_,List.mem_of_getElem? use_,colon ..⟩⟩,rfl,by rw [filled_size] at count; simpa using count,at_,?_⟩
  intro i src row_
  have hit : ((filled d).body.toList.drop 1)[i]? = some src := by simpa [Nat.add_comm] using row_
  obtain ⟨y,loc,declared⟩ := rows.get hit
  exact ⟨y,by simpa using loc,declared⟩

private theorem Row.original {j : Nat} (row : Row fields src next) (col : fields[j]? = some (x,some (f,mask)))
    (low : j < next.words.tail.length) :
    Select (some (f,mask)) src.words.tail[j]! next.words.tail[j]! ∧
    ∀ text, line next text = line src text := by
  obtain ⟨label,xs,ys,lhs,cells,rfl⟩ := row
  have ht : (line src (label::ys)).words.tail = ys := rfl
  rw [ht] at low
  have length : ys.length = xs.length := by simpa using Each.length cells
  have use_ : j < xs.length := length ▸ low
  obtain ⟨t,found,sel⟩ := cells.get (getElem?_pos xs j use_)
  rw [position,col] at sel
  obtain ⟨_,eq⟩ := List.getElem?_eq_some_iff.mp found
  simp only [lhs,ht,List.tail_cons,getElem!_pos ys j low,getElem!_pos xs j use_,eq]
  exact ⟨sel,fun _ => rfl⟩

/-- Rebinding the family name does not change the selected column or its rows. -/
theorem columnRows {fields : List Field} {j : Nat}
    (schema : Schema result (fields.map Prod.fst))
    (present : fields[j]? = some (ordinary k w,some (f,mask))) (col : Name k) (family : Name f)
    (origin : ∀ i src, (filled d).body[i+1]? = some src → ∃ next, result.body[i+1]? = some next ∧ Row fields src next)
    (ok : elaborate codes result locate = .ok out) :
    ∃ t ∈ out.toList.tail, t.header = line result.header (tableWords result.exported ["table",result.header.words[1]! ++ "." ++ k,type_ w]) ∧
      t.body.size = result.body.size-1 ∧ ∀ i src, (filled d).body[i+1]? = some src →
        ∃ n, MemberValue codes f mask src.words.tail[j]! n ∧ n < 2^w.bits ∧
          t.body[i]? = some (line src [toString n]) := by
  obtain ⟨cols,read_,_⟩ := bind_ok ok
  let u := result.header.words[1]!
  have entry_ : cols[j]? = some ⟨u ++ "." ++ k,k,.unsigned w⟩ := by
    have hit : (fields.map Prod.fst)[j]? = some (ordinary k w) := by simp [present]
    simpa [u] using shape_at ((columns_iff schema).mp read_).1 hit (read w col)
  obtain ⟨t,member,head_,size,cells⟩ := numeric_table schema read_ ok entry_ rfl
  obtain ⟨rows,valid,_⟩ := materialized schema read_ ok
  refine ⟨t,member,head_,size,?_⟩
  intro i src source
  obtain ⟨next,next_,pair⟩ := origin i src source
  obtain ⟨m,_,holds,data⟩ := valid.located next_
  have at_ : j < next.words.tail.length := by rw [←holds,data.2.1]; exact (Array.getElem?_eq_some_iff.mp entry_).1
  obtain ⟨selected,site⟩ := pair.original present at_
  obtain ⟨n,meaning,fit,emitted⟩ := cells i next next_
  rw [selected.meaning (Codes.FamilyName.simple family),Codes.literalPath family] at meaning
  rw [site] at emitted
  exact ⟨n,meaning,fit,emitted⟩

/-- The emitted unsigned table contains the ordinal or mask
    of each completed cell in the importing file's scope. -/
theorem table {j : Nat} (h : Schema (filled d) layout) (pos : layout[j]? = some (named k w f mask)) (col : Name k) (family : Name f)
    (qualified : qualify d find_ = .ok result) (ok : elaborate codes result locate = .ok out) :
    ∃ t ∈ out.toList.tail, t.header = line d.header (tableWords result.exported ["table",d.header.words[1]! ++ "." ++ k,type_ w]) ∧
      t.body.size = (expandMembers d.body).size-1 ∧ ∀ i src, (filled d).body[i+1]? = some src →
        ∃ n, MemberValue codes f mask src.words.tail[j]! n ∧ n < 2^w.bits ∧
          t.body[i]? = some (line src [toString n]) := by
  obtain ⟨fields,schema,same,width,present,origin⟩ := header h pos col family qualified
  obtain ⟨t,member,head_,size,cells⟩ := columnRows schema present col family origin ok
  rw [same,filled_name,filled_site] at head_
  exact ⟨t,member,head_,by rw [size,width],cells⟩

end Scope

end ViveProofs.CodeColumns
