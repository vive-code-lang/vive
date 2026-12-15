-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Catalog
import ViveProofs.Parser.Family.Lines.Templates
import ViveProofs.Parser.Family.Lookup.Expand
import ViveProofs.Codes.Lookup.Producer.Rows
import ViveProofs.Codes.Spelling.Packed
import ViveProofs.Wire.Component

/-! Literal and indexed lookups occupy one physical line per
    emitted row. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamily DeclarationFamilies)
namespace Lines
open Codes.Lookup.Producer
open Vive.Surface.Frame.CodeLookup (tables)
open Lookup (renderAll Library)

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
  have walk (cs : List Char) (prev : Char) (out : String) (safe : Single out) (valid : '\n' ∉ cs) :
      Single (Vive.Surface.Frame.Codes.macroName.go out prev cs) := by
    induction cs generalizing out prev with
    | nil => exact safe
    | cons c cs ih =>
      rw [Vive.Surface.Frame.Codes.macroName.go]
      simp only [List.mem_cons,not_or] at valid
      apply ih _ _ _ valid.2
      apply pushed
      · split <;> first | exact pushed safe (by decide) | exact safe
      · split <;> first | decide | exact upper (Ne.symm valid.1)
  exact walk _ _ _ (by decide) h

theorem namedMacro (h : Written ws) : Written (Vive.Surface.Frame.Codes.namedMacro ws) := by
  unfold Vive.Surface.Frame.Codes.namedMacro
  split <;> try exact h
  split <;> try exact h
  simp only [Written,List.forall_mem_cons] at h ⊢
  exact ⟨h.1,h.2.1,h.2.2.1,symbol h.2.1.memberName,h.2.2.2⟩

private theorem decimal_list (ns : List Nat) : Written (ns.map toString) := by
  intro s mem
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp mem
  exact number n

private theorem column (c : Render.Column) (group : Single c.group) : Written c.lines := by
  have table : Single c.name := (group.append (by decide : Single "_")).append (name (Render.suffix_name c.field))
  have width := name (Render.width_name c.table.width)
  have safe : Written ["table",c.name,CoreSyntax.Physical.Tables.spelling c.table.width] := by
    simp [Written,table,width]
    decide
  have title : Single c.header := c.header_eq ▸ safe.join (by decide : Single " ")
  have body : Single (Render.text c.ns) :=
    (by decide : Single "  ").append ((decimal_list c.ns).join (by decide : Single " "))
  simp [Written,Render.Column.lines,title,body]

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

private theorem table {key g : String} {xs : Array Nat} {bound : Nat} (group : Single g) (suffix_ : Single key) :
    Written (Vive.Surface.Frame.CodeLookup.Packing.table g key xs bound).toList := by
  have size_ : Single (Vive.Surface.Frame.CodeLookup.Packing.width bound) := by
    unfold Vive.Surface.Frame.CodeLookup.Packing.width
    repeat' first | split | decide
  have data := (decimal_list xs.toList).join (by decide : Single " ")
  simp [Render.table_eq,Written]
  repeat' first | apply And.intro | exact data | exact group | exact suffix_ | exact size_ | apply Single.append | decide

open Vive.Surface.Frame (BytePool) in
open Vive.Surface.Frame.CodeLookup.Single (Image) in
private theorem selected (img : Image) (group : Single g) :
    Written (img.render g).toList := by
  unfold Image.render
  rw [Array.toList_append,Array.toList_append]
  refine ((table group (by decide)).append (table group (by decide))).append ?_
  let key := (img.spellings.toList.flatMap fun item => item.1.toList).map UInt8.toNat
  have token : img.literal = BytePool.words key.toArray 1 := by
    simp [Image.literal,Image.foldBytes,
      key,BytePool.words,←Array.foldl_toList,List.flatMap,List.foldl_flatten,List.foldl_map,
      BytePool.words.put]
  rw [token]
  have data : Single (BytePool.words key.toArray 1) :=
    fun hit => (Grammar.ByteLiterals.decode_iff.mp (Codes.packed_literal key.toArray 1)).token.1 _ hit rfl
  simp [Written]
  repeat' first | apply And.intro | exact group | exact data | apply Single.append | decide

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

theorem lookup (h : Lookup.Expansion doc rows) (input : Written doc.header.words) : Written rows := by
  obtain ⟨r,ks,d,prep,_,lib,rfl⟩ := h
  have group : Single (Lookup.groupName doc) := by
    unfold Lookup.groupName
    apply Single.append (by decide : Single "_codes_")
    split
    · have absent : ¬Wire.Component.NameChar '\n' := by unfold Wire.Component.NameChar; decide
      exact fun h => absent (Wire.Component.alphabet h)
    · exact (second input).memberName
  obtain ⟨header,suffix⟩ := parts_written input
  have rest : Written r.plain := by
    rw [prep.1] at header
    exact (List.forall_mem_append.mp (List.forall_mem_append.mp header).1).1
  have last : Written [String.intercalate " " (r.plain ++ (Vive.Source.codeParts doc.header.words).2)] := by
    simp [Written]
    exact (rest.append suffix).join (by decide : Single " ")
  have map_ (visible : Bool) (xs : List String) (valid : Written xs) :
      Written (xs.map (Vive.Surface.Frame.CodeLookup.publish visible)) := by
    intro x mem
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
    unfold Vive.Surface.Frame.CodeLookup.publish
    split
    · exact (by decide : Single "pub ").append (valid _ hy)
    · exact valid _ hy
  unfold Lookup.emitted
  apply map_
  unfold Lookup.rendered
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
