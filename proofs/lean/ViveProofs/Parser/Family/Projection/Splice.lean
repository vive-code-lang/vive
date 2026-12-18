-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Lists
import ViveProofs.Parser.Family.Projection.Rows
import ViveProofs.Parser.Layout.Static.Members
import ViveProofs.Text.Qualified
import ViveProofs.CoreSyntax.Layouts.Order

/-! A projected splice selects one visible byte column. The result
    preserves all its encoded cells in declaration order. -/
namespace ViveProofs.Parser.Family.Projection
open Vive.Surface.Frame Vive.Surface.Frame.CodeProjection
open Vive.Core.Result (bind_ok)
open CoreSyntax.Layouts (Matches)
open Vive.Surface.Frame.CodeColumns (Column byteToken)

def Payload (a : CodeGroup.Attributes) (j : Nat) (row : Vive.Source.Line) (hex : String) :=
  ∃ raw, row.words[j+1]? = some raw ∧
    match a with
    | .compiled _ => hex = raw
    | .source .. => ∃ data, Grammar.ByteCells.Literal raw data ∧ hex = Text.Hex.encode data

private theorem value (a : CodeGroup.Attributes) (j : Nat) (row : Vive.Source.Line) (hex : String)
    (bytes : col.encoding = .bytes)
    (h : Vive.Surface.Frame.CodeColumns.byteValue a col j row = .ok hex) : Payload a j row hex := by
  cases col with
  | mk name field enc =>
    cases bytes
    unfold Vive.Surface.Frame.CodeColumns.byteValue at h
    split at h <;> try contradiction
    rename_i raw read
    refine ⟨raw,read,?_⟩
    cases a with
    | source => exact (ViveProofs.CodeColumns.bytes_iff (name := name) (label := field) {} row raw).mp h
    | compiled => cases h; rfl

def Rendered (attrs : CodeGroup.Attributes) (d : Vive.Source.Declaration) (name token : String) :=
  ∃ cs j, ∃ parts : List String,
    Vive.Surface.Frame.CodeColumns.columns d id = .ok cs ∧
    cs[j]?.map Column.name = some name ∧ cs[j]!.encoding = .bytes ∧
    Matches (Payload attrs j) (d.body.extract 1 d.body.size).toList parts ∧ token = byteToken (String.join parts)

theorem rendered {label token name : String}
    (layout : g.columns.get.val = Vive.Surface.Frame.CodeColumns.columns d id)
    (h : Vive.Surface.Frame.CodeColumns.columnToken g attrs d name label = .ok token) :
    Rendered attrs d name token := by
  unfold Vive.Surface.Frame.CodeColumns.columnToken at h
  rw [layout] at h
  obtain ⟨cs,cols,h⟩ := bind_ok h
  rw [ViveProofs.CodeColumns.Scope.findColumn_eq] at h
  split at h <;> try contradiction
  rename_i table field j index
  obtain ⟨hex,collect,h⟩ := bind_ok h
  cases h
  rw [Array.foldlM_start_stop,←Array.foldlM_toList,Lists.foldlM_mapM] at collect
  obtain ⟨parts,read,eq⟩ := bind_ok collect
  cases eq
  have same := Array.find?_some index
  have key : table = name := beq_iff_eq.mp same
  have hit : cs[j]? = some ⟨table,field,.bytes⟩ :=
    Array.mk_mem_zipIdx_iff_getElem?.mp (Array.mem_of_find?_eq_some index)
  refine ⟨cs,j,parts,cols,by simp [hit,key],by simp [getElem!_def,hit],?_,rfl⟩
  exact Matches.mapM (fun row hex => value attrs j row hex rfl) read

def Joined (codes : Codes) (label token : String) :=
  ∃ family field group attrs d, (label = family ++ "." ++ field ∧ '.' ∉ field.toList) ∧
    codes.group? (Vive.Source.labelPath family) = some group ∧ group.attributes = some attrs ∧
    Vive.Surface.Frame.CodeColumns.readAttributes attrs = .ok d ∧
    Rendered attrs d (d.header.words[1]! ++ "." ++ field) token

theorem joined {label token : String} (h : Vive.Surface.Frame.CodeColumns.joinedColumn codes label = .ok token) :
    Joined codes label token := by
  unfold Vive.Surface.Frame.CodeColumns.joinedColumn at h
  split at h <;> try contradiction
  rename_i family field key
  split at h <;> try contradiction
  rename_i group visible
  split at h <;> try contradiction
  rename_i attrs schema
  split at visible <;> try contradiction
  obtain ⟨d,body,h⟩ := bind_ok h
  exact ⟨family,field,group,attrs,d,Text.qualified_iff.mp key,visible,schema,body,
    rendered (ViveProofs.CodeColumns.Scope.declaration_index group schema body) h⟩

def Single (attrs : CodeGroup.Attributes) (index : Nat) (d : Vive.Source.Declaration) :=
  ∃ row, attrs.declaration.body[index+1]? = some row ∧
    let choice := {attrs.declaration with body := #[attrs.declaration.body[0]!,row]}
    match attrs with
    | .source _ _ true => Vive.Surface.Frame.CodeColumns.qualify choice id = .ok d
    | _ => d = choice

theorem single (h : Vive.Surface.Frame.CodeColumns.readRow attrs table index = .ok d) : Single attrs index d := by
  unfold Vive.Surface.Frame.CodeColumns.readRow at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i row item
  refine ⟨row,item,?_⟩
  cases attrs with
  | source _ _ pending => cases pending <;> first | exact h | cases h; rfl
  | compiled => cases h; rfl

private theorem ordinal (h : CodeGroup.value group family key = .ok index) :
    group.byName[key]? = some index := by
  unfold CodeGroup.value at h
  split at h <;> try contradiction
  rename_i n pos
  cases h
  exact pos

def Indexed (codes : Codes) (key : CodeLabel) (table token : String) :=
  ∃ group index attrs d, codes.group? key.family = some group ∧
    group.byName[key.member]? = some index ∧ group.attributes = some attrs ∧
    Single attrs index d ∧ Rendered attrs d table token

def Part (codes : Codes) (raw token : String) :=
  if raw.startsWith ".." && raw != ".." then Joined codes (raw.drop 2) token
  else if Vive.Core.ByteLiterals.quoted raw then token = raw
  else match CodeLabel.joined? raw codes with
    | none => token = raw
    | some key => match key.read with
      | .column name => Indexed codes key name.qualified token
      | _ => token = raw

theorem part {token : String} (h : Vive.Surface.Frame.CodeColumns.projectedPiece codes raw = .ok token) :
    Part codes raw token := by
  unfold Vive.Surface.Frame.CodeColumns.projectedPiece at h
  unfold Part
  by_cases all_ : raw.startsWith ".." && raw != ".."
  · simp only [all_,↓reduceIte,bind_pure] at h ⊢
    exact joined h
  simp only [all_,↓reduceIte,pure_bind] at h ⊢
  by_cases quoted : Vive.Core.ByteLiterals.quoted raw
  · simp only [quoted,↓reduceIte] at h ⊢
    cases h; rfl
  simp only [quoted,↓reduceIte,pure_bind] at h ⊢
  cases tag : CodeLabel.joined? raw codes with
  | none => simp only [tag] at h; cases h; rfl
  | some key =>
    simp only [tag] at h
    cases read : key.read with
    | ordinal | mask | count => simp only [read] at h ⊢; cases h; rfl
    | column name =>
      simp only [read] at h ⊢
      cases visible : codes.group? key.family with
      | none => simp [visible] at h
      | some g =>
        simp only [visible] at h
        obtain ⟨n,idx,h⟩ := bind_ok h
        cases schema : g.attributes with
        | none => simp [schema] at h
        | some attrs =>
          simp only [schema] at h
          obtain ⟨d,one,h⟩ := bind_ok h
          exact ⟨g,n,attrs,d,visible,ordinal idx,schema,single one,
            rendered (ViveProofs.CodeColumns.Scope.readRow_index g schema one) h⟩

def Pieces (scope : Codes) (sites : List ByteOperand) (inside : Bool) : List String → List String → Prop
  | [], ys => ys = []
  | token::rest, ys =>
    let input := nextPiece scope sites token
    ∃ part more, ys = part::more ∧
      (if inside then Part input.1 token part else part = token) ∧
      Pieces scope input.2 (token == "(" || (inside && token != ")")) rest more

theorem pieces {inside : Bool} (h : splicePieces codes sites inside xs = .ok ys) :
    Pieces codes sites inside xs ys := by
  induction xs generalizing sites inside ys with
  | nil => cases h; rfl
  | cons x xs ih =>
    rw [splicePieces] at h
    split at h
    · rename_i test
      obtain ⟨first,read,h⟩ := bind_ok h
      obtain ⟨more,made,h⟩ := bind_ok h
      cases h
      exact ⟨first,more,rfl,by simpa [test] using part read,ih made⟩
    · rename_i test
      simp only [pure_bind] at h
      obtain ⟨more,made,h⟩ := bind_ok h
      cases h
      exact ⟨x,more,rfl,by simp [test],ih made⟩

/-- Joining a quoted component keeps every operand's supplier in order. -/
theorem selectedOwners (quoted : Bool) (sites : List ByteOperand) (words : List String) :
    (selectedPieces quoted sites words).1.map ByteOperand.owner? = sites.map ByteOperand.owner? := by
  cases quoted <;> simp [selectedPieces, List.map_map, Function.comp_def]

def Rewritten (scope : Codes) (before after_ : ExpandedRow) :=
  let input := selectedPieces (before.text.contains '`')
    (FamilyColumns.pieces before (FamilyColumns.single before)) (Vive.Source.tokens before.text)
  after_ = before ∨ ∃ words,
    Pieces scope input.1 false input.2 words ∧
    after_ = ⟨"  " ++ String.intercalate " " words,{number:=before.origin.number,role:=Vive.Surface.Frame.FamilyColumns.single before}⟩

theorem rewritten (h : spliceRow scope path row = .ok result) : Rewritten scope row result := by
  simp only [spliceRow] at h
  split at h
  · simp only [pure_bind] at h
    split at h <;> try contradiction
    rename_i words made
    split at h
    · cases h; exact .inl rfl
    · cases h; exact .inr ⟨_,pieces made,rfl⟩
  · cases h; exact .inl rfl

def ByteCell (j : Nat) (row : Vive.Source.Line) (data : List UInt8) :=
  ∃ raw, row.words[j+1]? = some raw ∧ Grammar.ByteCells.Literal raw data

private theorem source_parts (h : Matches (Payload (.source decl names pending) j) rows parts) :
    ∃ values : List (List UInt8), Matches (ByteCell j) rows values ∧ parts = values.map Text.Hex.encode := by
  induction h with
  | nil => exact ⟨[],.nil,rfl⟩
  | cons one _ ih =>
    obtain ⟨_,cell,data,parsed,rfl⟩ := one
    obtain ⟨rest,matched,rfl⟩ := ih
    exact ⟨data::rest,.cons ⟨_,cell,parsed⟩ matched,rfl⟩

/-- A source splice decodes to the selected cells' bytes in row order. -/
theorem Rendered.source_bytes {name token : String} (h : Rendered (.source decl names pending) d name token) :
    ∃ cs j, ∃ values : List (List UInt8),
      Vive.Surface.Frame.CodeColumns.columns d id = .ok cs ∧
      cs[j]?.map Column.name = some name ∧ cs[j]!.encoding = .bytes ∧
      Matches (ByteCell j) (d.body.extract 1 d.body.size).toList values ∧
      Vive.Core.ByteLiterals.decode token = .ok values.flatten.toArray := by
  obtain ⟨cs,j,_,schema,field,bytes,parts,rfl⟩ := h
  obtain ⟨values,rows,rfl⟩ := source_parts parts
  exact ⟨cs,j,values,schema,field,bytes,rows,ViveProofs.CodeColumns.joined_bytes _⟩

theorem materialized (h : materialize grouped path codes move rs = .ok out) (mem : r ∈ out.toList) :
    ∃ item ∈ rs.toList, Rewritten codes item r := by
  unfold materialize at h
  split at h
  · have read := Vive.Core.Result.mapM_list (Vive.Core.Result.of_mapError h)
    exact (Matches.mapM (fun x y h => rewritten (scope:=codes) (path:=path) (row:=x) (result:=y) h) read).member mem
  · cases h
    exact ⟨r,mem,Or.inl rfl⟩

theorem Rewritten.site (h : Rewritten codes parent r) :
    r = parent ∨ ∃ role, r.origin = {number:=parent.origin.number,role} := by
  rcases h with rfl | ⟨_,_,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_,rfl⟩

/-- A selected static cell is a width-bounded unsigned value or
    the payload of one byte column in the same row. -/
def SelectedLiteral (codes : Vive.Surface.Frame.Codes) (group : CodeGroup) (name : String)
    (i : Nat) (token : String) :=
  (∃ n, Layout.Static.Column codes group name i n ∧ token = "word(" ++ toString n ++ ")") ∨
  ∃ attrs d cs field j hex, group.attributes = some attrs ∧ Single attrs i d ∧
    Vive.Surface.Frame.CodeColumns.columns d id = .ok cs ∧
    cs.zipIdx.find? (·.1.name == name) = some (⟨name,field,.bytes⟩,j) ∧
    Payload attrs j d.body[1]! hex ∧ token = byteToken hex

theorem literal_member {name token : String}
    (read : Vive.Surface.Frame.CodeColumns.readCell .row codes group name i = .ok token) :
    SelectedLiteral codes group name i token := by
  unfold Vive.Surface.Frame.CodeColumns.readCell at read
  split at read <;> try contradiction
  rename_i attrs found
  obtain ⟨d,row,read⟩ := bind_ok read
  obtain ⟨cs,cols,read⟩ := bind_ok read
  rw [ViveProofs.CodeColumns.Scope.findColumn_eq] at read
  split at read <;> try contradiction
  rename_i col j key
  obtain ⟨table,field,enc⟩ := col
  cases enc with
  | floating => contradiction
  | unsigned width =>
    apply Or.inl
    apply Layout.Static.wordColumn_iff.mp
    unfold Vive.Surface.Frame.CodeColumns.readCell
    cases attrs <;>
      simpa only [found,row,bind,Except.bind,cols,ViveProofs.CodeColumns.Scope.findColumn_eq,key] using read
  | bytes =>
    have hit := Array.find?_some key
    have same : table = name := beq_iff_eq.mp hit
    subst table
    rw [ViveProofs.CodeColumns.Scope.readRow_index group found row] at cols
    simp only [pure_bind] at read
    split at read <;> try contradiction
    rename_i raw cell
    cases attrs with
    | compiled =>
      cases read
      exact .inr ⟨_,d,cs,field,j,raw,found,single row,cols,key,⟨raw,cell,rfl⟩,rfl⟩
    | source rows names pending =>
      obtain ⟨hex,data,eq⟩ := bind_ok read
      cases eq
      have bytes := (ViveProofs.CodeColumns.bytes_iff (name := name) (label := field) _ _ raw).mp data
      exact .inr ⟨_,d,cs,field,j,hex,found,single row,cols,key,⟨raw,cell,bytes⟩,rfl⟩

/-- A named column reference appends one literal at the reference site
    using the selected family's own ordinal. -/
theorem literal_column {scope : Vive.Surface.Frame.Codes}
    (named : member ≠ "*") (one : member ≠ "[")
    (read : scope.expand out t family member (.column col)
      (some (Vive.Surface.Frame.CodeColumns.readCell .row codes)) = .ok result) :
    ∃ group i raw, scope.group? family = some group ∧ group.byName[member]? = some i ∧
      SelectedLiteral codes group col.qualified i raw ∧ result = out.push {t with text := raw} := by
  unfold Vive.Surface.Frame.Codes.expand at read
  simp only [Bool.and_eq_true,beq_iff_eq,named,one,false_and,if_false] at read
  split at read <;> try contradiction
  rename_i group found
  split at read <;> try contradiction
  rename_i i chosen
  split at read <;> try contradiction
  rename_i raw payload
  cases read
  exact ⟨group,i,raw,found,ordinal chosen,literal_member payload,rfl⟩

/-- A tuple prints the stored value. Source cells also have the
    declared unsigned, IEEE or byte meaning in the supplier's scope. -/
def TupleValue (codes : Vive.Surface.Frame.Codes) (attrs : CodeGroup.Attributes)
    (col : Column) (raw token : String) :=
  ∃ value, (match attrs with
    | .compiled _ => value = raw
    | .source .. => ViveProofs.CodeColumns.Meaning (attrs.scope codes) col raw value) ∧
    token = match col.encoding with
      | .bytes => byteToken value
      | .unsigned _ | .floating _ => "word(" ++ value ++ ")"

/-- Position zero names the member. Every following position uses the
    corresponding column in the prepared schema and the same source row. -/
theorem tuple_column {token : String}
    (found : group.attributes = some attrs)
    (read : Vive.Surface.Frame.CodeColumns.bindings codes group n = .ok rows)
    (atRow : rows[i]? = some row) (atCell : row[j+1]? = some token) :
    ∃ d cols col raw,
      Vive.Surface.Frame.CodeColumns.readAttributes attrs = .ok d ∧
      Vive.Surface.Frame.CodeColumns.columns d id = .ok cols ∧
      cols[j]? = some col ∧ d.body[i+1]!.words[j+1]? = some raw ∧
      TupleValue codes attrs col raw token := by
  unfold Vive.Surface.Frame.CodeColumns.bindings at read
  simp only [found] at read
  obtain ⟨d,prepared,read⟩ := bind_ok read
  obtain ⟨fields,layout,read⟩ := bind_ok read
  split at read <;> try contradiction
  simp only [pure_bind] at read
  obtain ⟨⟨name,_⟩,_,read⟩ := Vive.Core.Result.mapIdxM_source read atRow
  split at read <;> try contradiction
  obtain ⟨items,ok,equal⟩ := (ViveProofs.CodeColumns.readCells_iff ..).mp read
  rw [←Array.getElem?_toList,equal] at atCell
  have pick : items[j]? = some token := by simpa using atCell
  obtain ⟨⟨col,raw⟩,hit,read⟩ := Vive.Core.Result.mapM_source ok pick
  rw [ViveProofs.CodeColumns.Scope.declaration_index group found prepared] at layout
  have both : fields[j]? = some col ∧ d.body[i+1]!.words[j+1]? = some raw := by
    simpa [List.getElem?_zip_eq_some] using hit
  refine ⟨d,fields,col,raw,prepared,layout,both.1,both.2,?_⟩
  cases attrs with
  | compiled => exact ⟨raw,rfl,(Except.ok.inj read).symm⟩
  | source =>
    obtain ⟨data,value,printed⟩ := bind_ok read
    exact ⟨data,(ViveProofs.CodeColumns.cell_iff _ col).mp value,(Except.ok.inj printed).symm⟩

/-- When an archive holds a source field's checked encoding, both
    suppliers issue the same tuple token. -/
theorem TupleValue.archived {token saved : String}
    (authored : TupleValue codes (.source src names pending) col raw token)
    (encoded : ViveProofs.CodeColumns.Meaning (codes.inOwner names) col raw data)
    (archived : TupleValue other (.compiled doc) col data saved) : token = saved := by
  obtain ⟨value,h,rfl⟩ := authored
  obtain ⟨_,rfl,rfl⟩ := archived
  have a := (ViveProofs.CodeColumns.cell_iff (site := doc.header) _ col).mpr h
  have b := (ViveProofs.CodeColumns.cell_iff (site := doc.header) _ col).mpr encoded
  rw [Except.ok.inj (a.symm.trans b)]

end ViveProofs.Parser.Family.Projection
