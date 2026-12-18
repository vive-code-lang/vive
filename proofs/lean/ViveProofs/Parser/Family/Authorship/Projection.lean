-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Authorship.Template
import ViveProofs.Parser.Family.Composed.Named

/-! Projection locates synthesized headers and terminators at
    their source requests. Entries retain their complete maps. -/
namespace ViveProofs.Parser.Family
open Vive.Source (Files Texts)
open Vive.Surface.Frame (RowOrigin ExpandedRow DeclarationFamily DeclarationFamilies FamilyBody)
namespace Authorship
open Diagnostics.Substitution
open Vive.Surface.Frame.Substitution (instantiate)

open Vive.Surface.Frame.FamilyOutput (catalogDirective Writer catalogEnd)

private theorem remap (mapped : Mapped before r) (width : raw.length = before.length)
    (text : x.text = r.text) (changes : x.origin.changes = r.origin.changes) : Mapped raw x := by
  obtain ⟨row,ps,len,map⟩ := mapped
  refine ⟨row,ps,width.trans len,rfl,map.source,by rw [text]; exact map.output,?_⟩
  intro j
  simpa only [RowOrigin.column,changes] using map.column j

private theorem rendered (entry : Projection.Entry src group {text,origin:={number:=n}} k env raw) :
    raw.origin.file = none ∧ raw.origin.number = n ∧ (raw.origin.changes = [] ∨ Mapped text raw) := by
  let site : RowOrigin := {number:=n}
  have where_ := Diagnostics.Substitution.origin (digits:=false) site text k env "  "
  rcases Projection.spelling entry with rfl | ⟨_,_,_,rfl⟩
  · let segs := Diagnostics.Substitution.plan text k env "  " site
    let out := instantiate site text k env "  "
    have mapping : Assembly.Mapping text site out segs := by
      unfold out; rw [instantiate_eq]
      exact ⟨Assembly.fold_fragment _ _,originals ..,(fold_text segs ⟨"",site⟩).symm,fold_column segs site⟩
    exact ⟨where_.1,where_.2,.inr ⟨text,segs,rfl,rfl,mapping.source,mapping.output,mapping.column⟩⟩
  · exact ⟨rfl,where_.2,.inl rfl⟩

/-- A synthesized row points to a request. An edited member is strictly
    below the header and its edits map back to the original member. -/
private theorem requested (plan : Projection.Expansion path lines pos prev books index stop ys scope move)
    (live : pos < lines.size) (mem : r ∈ ys) :
    (scope.source?.isSome = false → r.origin.file = none) ∧
      ∃ j, ∃ hj : j < lines.size, r.origin.number = j+1 ∧
        (r.origin.changes = [] ∨ pos < j ∧ Mapped lines[j] r) := by
  have synthetic {i} (hi : i < lines.size) (at_ : ∃ role, r.origin = {number:=i+1,role}) :
      (scope.source?.isSome = false → r.origin.file = none) ∧
        ∃ j, ∃ hj : j < lines.size, r.origin.number = j+1 ∧
          (r.origin.changes = [] ∨ pos < j ∧ Mapped lines[j] r) := by
    obtain ⟨_,at_⟩ := at_
    rw [at_]; exact ⟨fun _ => rfl,i,hi,rfl,.inl rfl⟩
  have ok : Projection.Binds (fun _ => True) index.codes path := by
    refine ⟨fun _ _ _ => True.intro, ?_⟩
    intro _ _ _ _ _ d _ _
    cases d <;> simp [Projection.Preserves]
  rcases Projection.row_origin plan ok True.intro mem with hd | ⟨_,_,s,sch,eq⟩ | ⟨i,hi,later,env,k,_,_,_,entry,mark,derived⟩
  · exact synthetic live ⟨_,Projection.intro_site hd⟩
  · obtain ⟨i,hi,site⟩ := sch.site
    apply synthetic hi
    rw [eq]
    unfold Vive.Surface.Frame.CodeProjection.bindColumns
    split
    · exact ⟨_,site⟩
    · dsimp only; rw [site]; exact ⟨_,rfl⟩
  · obtain ⟨file,loc,edits⟩ := rendered entry
    rcases derived.site.symm with generated|rfl
    · obtain ⟨role,found⟩ := generated
      exact synthetic hi ⟨role,by simpa only [mark.number,loc] using found⟩
    refine ⟨fun h => by rw [mark.bare h,file],i,hi,mark.number.trans loc,?_⟩
    rcases edits with clear|mapped
    · exact .inl (mark.changes.trans clear)
    · exact .inr ⟨later,remap mapped rfl mark.text mark.changes⟩

theorem projected (plan : Projection.Expansion path lines pos prev books index stop ys) (live : pos < lines.size)
    (src : (path,text) ∈ texts) (read : CoreSyntax.Comments.Input text lines) : All texts path ys := by
  intro r mem
  obtain ⟨owner,i,hi,no,orig⟩ := requested plan live mem
  obtain ⟨raw,hit,len⟩ := authored read hi
  refine ⟨text,raw,by rw [owner rfl]; exact src,no.symm ▸ hit,?_⟩
  rcases orig with clear | ⟨_,mapped⟩
  · exact .inr (.inr (.inr ⟨clear,.inl ⟨lines,pos,prev,books,index,stop,ys,read,plan,mem⟩⟩))
  · exact .inl (remap mapped len rfl rfl)

theorem Captured.copy {body : FamilyBody} (h : Captured text body) (live : i < body.rows.size) (copy : Composed.Copy path body env i r) :
    Output.Located text body.rows[i] (body.slot i env.values) r := by
  unfold Composed.Copy at copy
  rw [getElem!_pos body.rows i live] at copy
  obtain ⟨segs,_,map⟩ := copy.mapping
  obtain ⟨raw,pos,width⟩ := h _ live
  exact ⟨raw,segs,pos.2,width,copy.origin.2,copy.origin.1,map⟩

theorem Captured.stamped {body : FamilyBody} (src : Captured text body) (live : i < body.rows.size)
    (copy : Composed.Stamped file body env i x) (home : (file,text) ∈ texts)
    (boundary := x.origin.boundary) : Original texts path {x with origin.boundary := boundary} := by
  obtain ⟨r,read,rfl⟩ := copy
  obtain ⟨raw,ps,pos,len,no,_,map⟩ := src.copy live read
  let out := {(env.record file body.rows[i]! r) with origin.boundary := boundary}
  have stamped : Output.Located text body.rows[i]
      {number:=Composed.line body i, file:=some file, fragment:=out.origin.fragment} out :=
    ⟨raw,ps,pos,len,no,rfl,⟨rfl,map.source,map.output,map.column⟩⟩
  exact located stamped (Nat.zero_lt_succ _) rfl home

theorem catalog {w : Writer} {body : FamilyBody} (live : i < body.rows.size) (yes : catalogDirective (Vive.Surface.Frame.FamilyOutput.directive body w.mask i))
    (ok : w.catalog body env i (catalogEnd body i) = .ok out)
    (source : Captured text body) (home : (w.path,text) ∈ texts) : All texts path out.toList := by
  rcases Composed.catalog ok with generated | ⟨title,members,labels,_,read,_,output⟩
  rotate_left
  · intro x hit
    rcases List.mem_append.mp (output ▸ hit) with label | row
    · obtain ⟨s,_,rfl⟩ := List.mem_map.mp label
      obtain ⟨raw,site,_⟩ := source i live
      exact ⟨text,raw,home,site,.inr (.inr (.inr ⟨rfl,.inr ⟨w,body,env,i,out,source,live,yes,ok,hit⟩⟩))⟩
    · obtain ⟨j,_,hi,stamp⟩ := read x row
      have bound : catalogEnd body i ≤ body.rows.size := (FamilyBody.seek_bounds ..).2 live
      exact source.stamped (Nat.lt_of_lt_of_le hi bound) stamp home
  obtain ⟨title,_,_,_,_,plan,eq⟩ := Projection.nested generated
  have inside : 0 < (Projection.sourceRows body i (catalogEnd body i) title.text).size := by
    have after_ : i+1 ≤ catalogEnd body i := (FamilyBody.seek_bounds ..).1
    simp only [Projection.sourceRows,Array.set!_eq_setIfInBounds,Array.size_setIfInBounds,Array.size_extract]
    omega
  intro x hit
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp (eq ▸ hit)
  obtain ⟨_,j,hj,no,orig⟩ := requested plan inside mem
  obtain ⟨hj,cell⟩ := Projection.rowAt hj
  obtain ⟨raw,at_,len⟩ := source (i+j) hj
  have location : (w.relocate (body.first+i) r.origin).number = body.first+(i+j)+1 := by
    simp only [Writer.relocate,no]; omega
  refine ⟨text,raw,home,location.symm ▸ at_,?_⟩
  rcases orig with clear | ⟨pos,mapped⟩
  · exact .inr (.inr (.inr ⟨clear,.inr ⟨w,body,env,i,out,source,live,yes,ok,hit⟩⟩))
  · rw [cell,if_neg (by omega : 0 ≠ j)] at mapped
    exact .inl (remap mapped len rfl rfl)

end Authorship

end ViveProofs.Parser.Family
