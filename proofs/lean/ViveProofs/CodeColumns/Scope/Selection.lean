-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Lists
import ViveProofs.CodeColumns.Scope.Qualification

namespace ViveProofs.CodeColumns.Scope
open Vive.Surface.Frame (CodeGroup Tables)
open Vive.Surface.Frame.CodeColumns
open Vive.Source (Line Declaration)

private theorem expanded (site : Line) (rows : List Line) :
    let body := expandMembers (site :: rows).toArray
    body[0]? = some site ∧ (rows = [] → body.size = 1) := by
  unfold expandMembers
  simp only [Lists.append_groups]
  simp only [List.getElem?_toArray,List.getElem?_cons_zero,Option.map_some]
  split
  · rename_i fields h
    have tag : site.words = "columns" :: fields := Option.some.inj h
    have head_ : groupedRow site = [site] := by simp [groupedRow,tag]
    split <;> simp [head_] <;> intro h <;> simp [h]
  · simp

private theorem complete_head (hx : xs[0]? = ys[0]?) :
    (completeCells xs)[0]? = (completeCells ys)[0]? := by
  unfold completeCells
  simp only [hx]
  split
  · split <;> simp [hx]
  · exact hx

private theorem schema_eq (h : a.header = b.header) (s : a.body[0]? = b.body[0]?) :
    schema? a = schema? b := by simp only [schema?,h,s]

private theorem first_eq {a b : Array Line} (s : a[0]? = b[0]?) :
    a[0]! = b[0]! := by simp [getElem!_def,s]

private theorem columns_eq (h : a.header = b.header) (s : a.body[0]? = b.body[0]?) :
    columns a id = columns b id := by
  simp only [columns,schema_eq h s,h,first_eq s]

private theorem qualified_head (hh : (filled a).header = (filled b).header)
    (hs : (filled a).body[0]? = (filled b).body[0]?) (size : (filled b).body.size = 1)
    (ok : qualify a id = .ok d) :
    ∃ e, qualify b id = .ok e ∧ columns d id = columns e id := by
  have eq := schema_eq hh hs
  have text := first_eq hs
  have plain (no : ∀ fields, Schema (filled a) fields →
      fields.any (·.contains '<') = false ∧ fields.any (·.endsWith ":word") = false) :
      ∃ e, qualify b id = .ok e ∧ columns d id = columns e id := by
    rw [unchanged no] at ok
    cases Except.ok.inj ok
    exact ⟨filled b, unchanged (fun f h => no f ((schema_iff _).mp (eq.trans ((schema_iff _).mpr h)))), columns_eq hh hs⟩
  cases found : schema? (filled a) with
  | none => exact plain (by simp [←schema_iff,found])
  | some fields =>
    have sa := (schema_iff _).mp found
    have sb := (schema_iff _).mp (eq.symm.trans found)
    cases named : fields.any (·.contains '<') with
    | true =>
      obtain ⟨names,rows,cols,_,rfl⟩ := (qualify_iff sa named).mp ok
      have only : (filled b).body.toList.drop 1 = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [List.length_drop,Array.length_toList,size]
      refine ⟨_,(qualify_iff sb named).mpr ⟨names,[],cols,by rw [only]; exact .nil,rfl⟩,columns_eq hh ?_⟩
      simp [text]
    | false =>
      cases alias_ : fields.any (·.endsWith ":word") with
      | false =>
        apply plain
        intro f has
        cases Option.some.inj (found.symm.trans ((schema_iff _).mpr has))
        exact ⟨named,alias_⟩
      | true =>
        obtain ⟨names,cols,rfl⟩ := (alias_iff sa named alias_).mp ok
        refine ⟨_,(alias_iff sb named alias_).mpr ⟨names,cols,rfl⟩,columns_eq hh ?_⟩
        obtain ⟨_,_,some_,_⟩ := sa
        have pos := (Array.getElem?_eq_some_iff.mp some_).1
        simp [Array.set!_eq_setIfInBounds,pos,size,text]

private theorem schemaOnly (d : Declaration) (s : Line) (rows : List Line)
    (run : qualify {d with body := (s :: rows).toArray} id = .ok prepared) :
    ∃ e, qualify {d with body := #[s]} id = .ok e ∧ columns prepared id = columns e id := by
  apply qualified_head (a := {d with body := (s :: rows).toArray}) (b := {d with body := #[s]}) rfl _ _ run
  · exact complete_head ((expanded s rows).1.trans (expanded s []).1.symm)
  · rw [filled_size]
    exact (expanded s []).2 rfl

private theorem take_head (body : Array Line) :
    body.extract 0 1 = body[0]?.toList.toArray := by
  apply Array.toList_inj.mp
  rw [Array.toList_extract,List.toList_toArray]
  cases body with
  | mk ws =>
    change ws.extract 0 1 = ws.toArray[0]?.toList
    cases ws <;> simp [List.extract]

private theorem first (attrs : CodeGroup.Attributes) (body : Array Line)
    (run : attrs.prepare {attrs.declaration with body} = .ok d) :
    ∃ e, attrs.prepare {attrs.declaration with body := body.extract 0 1} = .ok e ∧
      columns d id = columns e id := by
  cases body with
  | mk ws =>
    cases ws with
    | nil => exact ⟨d,run,rfl⟩
    | cons site rows =>
      have head : (⟨site :: rows⟩ : Array Line)[0]? = some site := by
        change (site :: rows).toArray[0]? = _
        simp
      rw [take_head,head]
      change ∃ e, attrs.prepare {attrs.declaration with body := #[site]} = .ok e ∧
        columns d id = columns e id
      unfold CodeGroup.Attributes.prepare at run ⊢
      split at run
      · exact schemaOnly _ site rows run
      · cases Except.ok.inj run
        exact ⟨_,rfl,columns_eq rfl (by simp)⟩

theorem findColumn_eq (fields : Array Column) (name : String) :
    findColumn? fields name = fields.zipIdx.find? (·.1.name == name) := by
  unfold findColumn?
  rw [Array.findIdx?_eq_fst_find?_zipIdx]
  change ((fields.zipIdx.find? (·.1.name == name)).map Prod.snd).map _ = _
  rcases q : fields.zipIdx.find? (·.1.name == name) with _ | ⟨field,j⟩ <;> rw [q]
  · rfl
  · simp [getElem!_def,Array.mk_mem_zipIdx_iff_getElem?.mp (Array.mem_of_find?_eq_some q)]

/-- The schema determines the typed fields and their order. Preparing
    one row or a whole declaration produces the same index. -/
private theorem index_from (g : CodeGroup) (found : g.attributes = some attrs) (body : Array Line)
    (same : attrs.declaration.body[0]? = body[0]?)
    (run : attrs.prepare {attrs.declaration with body} = .ok d) :
    g.columns.get.val = columns d id := by
  obtain ⟨e,ok,eq⟩ := first attrs body run
  have take : attrs.declaration.body.extract 0 1 = body.extract 0 1 := by rw [take_head,take_head,same]
  rw [g.columns.get.property,found]
  simp only [CodeGroup.columnIndex,take,ok,bind,Except.bind,eq]

theorem column_index (g : CodeGroup) (found : g.attributes = some attrs)
    (hit : attrs.declaration.body[i+1]? = some row)
    (run : attrs.prepare {attrs.declaration with body := #[attrs.declaration.body[0]!,row]} = .ok d) :
    g.columns.get.val = columns d id := by
  have pos : 0 < attrs.declaration.body.size := Nat.lt_of_le_of_lt (Nat.zero_le _) (Array.getElem?_eq_some_iff.mp hit).1
  apply index_from g found _ _ run
  rw [getElem!_pos attrs.declaration.body 0 pos]
  simp [pos]

theorem declaration_index (g : CodeGroup) (found : g.attributes = some attrs)
    (run : readAttributes attrs = .ok d) :
    g.columns.get.val = columns d id :=
  index_from g found attrs.declaration.body rfl run

theorem readRow_index (g : CodeGroup) (found : g.attributes = some attrs)
    (run : readRow attrs table i = .ok d) :
    g.columns.get.val = columns d id := by
  unfold readRow at run
  dsimp only at run
  split at run <;> try contradiction
  rename_i row hit
  exact column_index g found hit run

private theorem names (entries : List (Column × Nat)) (acc : Tables) (a : CodeGroup.Attributes) (key : String) :
    (entries.foldlM (m := Id) (fun kinds (col,j) => CodeGroup.columnKinds.choose a kinds j col) acc).contains key ↔
      acc.contains key ∨ ∃ p ∈ entries, p.1.field = key := by
  induction entries generalizing acc with
  | nil => simp [List.foldlM]
  | cons p entries ih =>
    obtain ⟨col,j⟩ := p
    change (entries.foldlM (m := Id) _ (CodeGroup.columnKinds.choose a acc j col)).contains key ↔ _
    rw [ih]
    simp only [CodeGroup.columnKinds.choose,Std.HashMap.contains_insert,Bool.or_eq_true,beq_iff_eq,
      List.mem_cons,or_and_right,exists_or,exists_eq_left]
    simp [or_left_comm,or_comm,or_assoc]

private theorem known_field (a : CodeGroup.Attributes) (fields : Array Column) (key : String) :
    (Vive.Analysis.Indexed.foldlArrayM (m := Id) fields {} (CodeGroup.columnKinds.choose a)).contains key ↔
      ∃ j, ∃ h : j < fields.size, fields[j].field = key := by
  unfold Vive.Analysis.Indexed.foldlArrayM
  rw [names]
  simp only [Std.HashMap.contains_empty, Bool.false_eq_true, false_or, List.mem_zipIdx_iff_getElem?,
    Array.getElem?_toList, Array.getElem?_eq_some_iff]
  constructor
  · rintro ⟨⟨col,j⟩,⟨h,eq⟩,name⟩
    exact ⟨j,h,by simpa [eq] using name⟩
  · rintro ⟨j,h,name⟩
    exact ⟨(fields[j],j),⟨h,rfl⟩,name⟩

/-- A member field carries its family's identity and occurs in that
    family's typed schema. Membership masks have their own selector. -/
theorem member_field (g : CodeGroup) (field : String) (found : g.attributes = some attrs)
    (read : readAttributes attrs = .ok d) :
    g.column? field = some target ↔
      (∃ fields, columns d id = .ok fields ∧ ∃ j, ∃ h : j < fields.size, fields[j].field = field) ∧
      ⟨g.family,field⟩ = target := by
  unfold CodeGroup.column?
  rw [g.columns.get.kinds.get.property,declaration_index g found read,found]
  cases columns d id <;>
    simp [CodeGroup.columnKinds,guard,bind,Except.bind,Option.bind_eq_some,pure,Except.pure,Except.toOption,
      known_field]

end ViveProofs.CodeColumns.Scope
