-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Delimiter
import ViveProofs.Parser.Family.Lines.Templates
import ViveProofs.Parser.Family.Lookup.Expand
import ViveProofs.Codes.Lookup.Producer.Rows

/-! Literal and indexed lookups occupy one physical line per
    emitted row. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamily DeclarationFamilies)
namespace Lines
open CoreSyntax.Unicode (Sentence)
open Codes.Lookup.Producer
open Vive.Surface.Frame.CodeLookup (tables)
open Lookup (renderAll Library)

private theorem sentence (src : Sentence cs ws) (line : '\n' ∉ cs) : Written ws := by
  induction src with
  | eof | comment => simp [Written]
  | gap _ _ ih => exact ih (fun m => line (.tail _ m))
  | left _ ih => exact List.forall_mem_cons.mpr ⟨(by decide : Single "("),ih (fun m => line (.tail _ m))⟩
  | right _ ih => exact List.forall_mem_cons.mpr ⟨(by decide : Single ")"),ih (fun m => line (.tail _ m))⟩
  | word first _ ih =>
    rw [first.split] at line
    simp only [List.mem_append,not_or] at line
    exact List.forall_mem_cons.mpr ⟨line.1,ih line.2⟩

theorem words (h : Single s) : Written (Vive.Source.tokens s) := sentence ((CoreSyntax.Unicode.tokens_iff _).mp rfl) h

private theorem upper {c : Char} (h : c ≠ '\n') : c.toUpper ≠ '\n' := by
  unfold Char.toUpper
  dsimp only
  split
  · have valid : (c.toNat-32).isValidChar := by unfold Nat.isValidChar; omega
    rw [Char.ofNat,dif_pos valid]
    intro eq
    have same := congrArg Char.toNat eq
    change c.toNat-32 = 10 at same
    omega
  · exact h

private theorem pushed (h : Single s) (clean : c ≠ '\n') : Single (s.push c) :=
  h.append (by simpa [Single] using Ne.symm clean : Single (String.singleton c))

private theorem symbol (h : Single s) : Single (Vive.Surface.Frame.Codes.macroName s) := by
  simp only [Vive.Surface.Frame.Codes.macroName,Std.Range.forIn'_eq_forIn'_range',List.forIn'_eq_foldlM,Id.run,pure_bind]
  simp only [bind,pure,Functor.map,←List.foldl_eq_foldlM]
  apply List.foldlRecOn (motive := fun v : ForInStep (MProd Char String) => Single v.value.2)
  · exact (by decide : Single "VIVE_CODES_")
  intro x hx a _
  cases x with
  | done => exact hx
  | yield =>
    have char {i : Nat} (hi : i < s.toList.toArray.size) : s.toList.toArray[i].toUpper ≠ '\n' := by
      apply upper
      intro eq
      apply h
      simpa only [eq,List.toList_toArray] using Array.mem_toList_iff.mpr (Array.getElem_mem hi)
    dsimp only
    split
    · exact pushed (pushed hx (by decide : '_' ≠ '\n')) (char _)
    · exact pushed hx (char _)

theorem namedMacro (h : Written ws) : Written (Vive.Surface.Frame.Codes.namedMacro ws) := by
  unfold Vive.Surface.Frame.Codes.namedMacro
  split <;> try exact h
  split <;> try exact h
  simp only [Written,List.forall_mem_cons] at h ⊢
  exact ⟨h.1,h.2.1,h.2.2.1,symbol h.2.1,h.2.2.2⟩

private theorem decimal_list (ns : List Nat) : Written (ns.map toString) := by
  intro s mem
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp mem
  exact number n

private theorem column (c : Render.Column) (group : Single c.group) : Written c.lines := by
  have table : Single c.name := (group.append (by decide : Single "_")).append (name (Render.suffix_name c.field))
  have width := name (Render.width_name c.table.width)
  have safe : Written ["private","table",c.name,CoreSyntax.Physical.Tables.spelling c.table.width] := by
    simp [Written,table,width]
    decide
  have title : Single c.header := c.header_eq ▸ safe.join (by decide : Single " ")
  have body : Single (Render.text c.ns) :=
    (by decide : Single "  ").append ((decimal_list c.ns).join (by decide : Single " "))
  simp [Written,Render.Column.lines,title,body]
  decide

private theorem push {xs : Array String} (out : Written xs.toList) (line : Single s) :
    Written (xs.push s).toList := by
  rw [Array.push_toList]
  exact out.append (by simp [Written,line])

private theorem literal_word (n : UInt64) : Single (toString n) := number n.toNat

open Vive.Surface.Frame.CodeLookup.Literals (rows) in
private theorem literals (op : Single operation) : Written (rows operation ks).toList := by
  simp only [rows,Std.Range.forIn_eq_forIn_range',List.forIn_eq_foldlM,Id.run,pure_bind]
  simp only [bind,pure,Functor.map,←List.foldl_eq_foldlM,show ∀ x : String, toString x = x from fun _ => rfl]
  refine push (push ?_ (by decide)) (by decide)
  apply List.foldlRecOn (motive := fun v : ForInStep (Array String) => Written v.value.toList)
  · simp [Written]
    repeat' first | apply And.intro | exact op | exact number _ | apply Single.append | decide
  intro x hx a _
  cases x with
  | done => exact hx
  | yield =>
    dsimp only
    refine push (push ?_ ?_) ?_
    all_goals repeat' first | exact number _ | apply Single.append | decide
    apply List.foldlRecOn (motive := fun v : ForInStep (Array String) => Written v.value.toList)
    · apply push hx
      repeat' first | exact number _ | apply Single.append | decide
    intro b hb pos _
    cases b with
    | done => exact hb
    | yield =>
      dsimp only
      apply push (push hb ?_) ?_
      all_goals repeat' first | exact number _ | exact literal_word _ | apply Single.append | decide | split

private theorem packed (group : Single g) : Written (tables g xs).1.toList := by
  rw [Render.rendered]
  intro row mem
  obtain ⟨f,_,src⟩ := List.mem_flatMap.mp mem
  exact column (Render.column g f xs) group row src

private theorem table {key g : String} {xs : List Nat} {bound : Nat} (group : Single g) (suffix_ : Single key) :
    Written (Vive.Surface.Frame.CodeLookup.Packing.table g key xs bound).toList := by
  have size_ : Single (Vive.Surface.Frame.CodeLookup.Packing.width bound) := by
    unfold Vive.Surface.Frame.CodeLookup.Packing.width
    repeat' first | split | decide
  have data := (decimal_list xs).join (by decide : Single " ")
  simp [Vive.Surface.Frame.CodeLookup.Packing.table,Written]
  repeat' first | apply And.intro | exact data | exact group | exact suffix_ | exact size_ | apply Single.append | decide

private theorem selected (img : Vive.Surface.Frame.CodeLookup.Single.Image) (group : Single g) :
    Written (img.render g).toList := by
  unfold Vive.Surface.Frame.CodeLookup.Single.Image.render
  rw [Array.toList_append,Array.toList_append]
  exact ((table group (by decide)).append (table group (by decide))).append (table group (by decide))

private theorem parameters (shape : Vive.Surface.Frame.CodeLookup.Single.Shape) : Written shape.parameters := by
  unfold Vive.Surface.Frame.CodeLookup.Single.Shape.parameters
  simp only [Written,List.forall_mem_cons]
  refine ⟨?_,?_,literal_word _,decimal_list _⟩
  · split <;> decide
  split <;> repeat' first | exact number _ | apply Single.append | decide

private theorem library (d : Library ks f) (bound : Written args) :
    Written (renderAll f args) := by
  have env := environment f.names.toList bound
  intro row mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  exact ordinary ((definition d).at_ i) (by decide : Single "") env

private theorem second (h : Written ws) : Single ws[1]! := by
  rw [getElem!_def]
  cases hit : ws[1]? with
  | none => exact (by decide : Single "")
  | some s => exact h.value hit

theorem parts_written (input : Written ws) :
    Written (Vive.Source.codeParts ws).1 ∧ Written (Vive.Source.codeParts ws).2 := by
  unfold Vive.Source.codeParts
  dsimp only
  split
  · apply List.forall_mem_append.mp
    rw [List.take_append_drop]
    exact input
  · rw [CoreSyntax.span_eq]
    apply List.forall_mem_append.mp
    rw [List.takeWhile_append_dropWhile]
    exact input

def FormWritten : Vive.Source.Catalog → Prop
  | .block => True
  | .row _ first rest => Written (first :: rest)
  | .layout _ schema => Written schema

theorem form_written (input : Written ws) : FormWritten (Vive.Source.catalog ws) := by
  have tail := (parts_written input).2
  unfold Vive.Source.catalog
  split
  · simp [FormWritten,Written]
  · rename_i h
    rw [h] at tail
    exact (List.forall_mem_cons.mp tail).2
  · rename_i h
    rw [h] at tail
    exact tail
  · trivial

theorem lookup (h : Lookup.Expansion doc rows) (input : Written doc.header.words) : Written rows := by
  obtain ⟨r,ks,d,prep,_,lib,rfl⟩ := h
  have group : Single (Lookup.groupName doc) := (by decide : Single "_codes_").append (second input)
  obtain ⟨header,suffix⟩ := parts_written input
  have rest : Written r.plain := by
    rw [prep.1] at header
    exact (List.forall_mem_append.mp (List.forall_mem_append.mp header).1).1
  have last : Written [String.intercalate " " (r.plain ++ (Vive.Source.codeParts doc.header.words).2)] := by
    simp [Written]
    exact (rest.append suffix).join (by decide : Single " ")
  unfold Lookup.emitted Lookup.rendered
  split
  · exact (literals (name prep.2)).append last
  · let t := tables (Lookup.groupName doc) ks.toArray
    have a : Written t.1.toList := packed group
    have b : Written (renderAll d [r.operation,Lookup.groupName doc,toString t.2.1,toString t.2.2]) :=
      library lib (by simp [Written,name prep.2,group,number])
    exact (a.append b).append last
  · rename_i img _
    have b : Written (r.operation :: Lookup.groupName doc :: img.shape.parameters) :=
      List.forall_mem_cons.mpr ⟨name prep.2,List.forall_mem_cons.mpr ⟨group,parameters _⟩⟩
    exact ((selected img group).append (library lib b)).append last

end Lines

end ViveProofs.Parser.Family
