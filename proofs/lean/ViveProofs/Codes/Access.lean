-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Subset
import ViveProofs.Codes.Archive
import Vive.Surface.Frame.CodeNames.Data
import Vive.Surface.Frame.Expressions.Place

/-! Qualified reads, owning columns and whole-family membership. -/
namespace ViveProofs.Codes
open Vive.Surface.Frame
open Vive.Source (labelName)
open Vive.Surface (Token ColumnName Cursor Site)

/-- A literal uses the defining file unless this invocation has
    issued the same kind of declaration before the supplied position. -/
theorem defining_scope (cs : Codes) (site : Site) (name : String)
    (scope : cs.definition? site = some owner) :
    (cs.atSite site before?).group? name = (if cs.sibling (cs.owner? site) (·.codes) name before? then cs.group? name else owner.codes[name]?.bind cs.provider?) ∧
    (cs.atSite site before?).namedRows? name = (if cs.sibling (cs.owner? site) (·.tables) name before? then cs.namedRows? name else owner.tables[name]?.bind cs.providerRows?) := by
  simp [Codes.atSite,scope,Codes.inDefinition,Vive.Surface.Frame.Codes.group?,Codes.namedRows?,NamedRows.merge?]

/-- A cell leaves a known provider only for an earlier catalog
    from this same invocation. -/
theorem label_caller_iff (cs : Codes) (owner : ModuleSite) (before : Nat) (name : String)
    (provider : cs.declaration? owner.file = some ns) :
    cs.labelReader (some owner) (some before) name = none ↔
      ∃ i src, owner.instance? = some i ∧ cs.issued.get.codes[name]? = some src ∧
        src.call? = some (owner.file,i) ∧ src.line < before := by
  cases inst : owner.instance? <;> cases known : cs.issued.get.codes[name]? <;>
    simp [Codes.labelReader,provider,Codes.sibling,Vive.Source.Issuers.owns,inst,known]

/-- Only the owning dictionary supplies a declared column. A method
    call after a qualified ordinal has its usual receiver. -/
def property? (codes : Codes) (f key : String) (tail : List Token) : Option CodeRead :=
  if tail[0]?.any (·.text == ".") && !tail[2]?.any (·.text == "(") && Vive.Identifier.valid key true
  then tail[1]?.bind fun t => CodeRead.suffix? codes f t.text else none

def values (family : String) (t : Token) (i : Nat) : CodeRead → List Token
  | .ordinal | .count => [token t i]
  | .mask => [token t (1 <<< i)]
  | .column table => [(ColumnName.mk family table.field).token t.toSite,t.toSite.token "[",token t i,t.toSite.token "]"]

private theorem written {family sep item : Token} (plain : CodeLabel.joined? family.operandName.text (cs.atSite family.toSite) = none)
    (member : labelName item.text ≠ "*") (scalar : tail[0]?.any (·.text == "[") = false)
    (resolved : labelName family.operandName.text = family.operandName.text) (selector : sep.text = "::") :
    let prop := property? (cs.atSite family.toSite) family.operandName.text (labelName item.text) tail
    reference cs none family (sep::item::tail) =
      some ⟨family.operandName.text,labelName item.text,if prop.isSome then 4 else 2,prop.getD .ordinal⟩ := by
  by_cases dot : tail[0]?.any (·.text == ".") = true <;>
    simp [property?,reference,atRef,label,plain,member,scalar,resolved,selector,dot]
  split
  · cases tail[1]?.bind (fun t => CodeRead.suffix? (cs.atSite family.toSite) family.operandName.text t.text) <;> simp
  · rfl

private theorem member_name (h : Has raw key i) : key ≠ "*" ∧ key ≠ "[" := by
  obtain ⟨_,⟨_,_,read⟩,entry⟩ := h
  have plain := ((read.legal Indexed.empty.legal).bounds _ entry).1
  constructor <;> intro eq <;> subst key
  · exact (by unfold Grammar.Lexical.Initial; decide : ¬ Grammar.Lexical.Initial '*') plain.1
  · exact (by unfold Grammar.Lexical.Initial; decide : ¬ Grammar.Lexical.Initial '[') plain.1

theorem fragment_tag {read : CodeRead} (scope : group? cs f = some g) (rows : Group g keys)
    (hit : Has keys key i) (fits : read = CodeRead.mask → i < 64) :
    fragment cs path pre t f key read = .ok (values f t i read) := by
  have value := rows.member_iff.mpr hit
  cases read <;> simp_all [fragment,member_name hit,values]

/-- Substitution of any qualified read follows the source family's
    numbering, including when another family assigns the same ordinal. -/
theorem substitute {family sep item : Token} (name : Grammar.Lexical.Name family.operandName.text)
    (scope : group? (cs.atSite family.toSite) family.operandName.text = some g) (rows : Group g keys)
    (selector : sep.text = "::") (member : Has keys (labelName item.text) i)
    (scalar : tail[0]?.any (·.text == "[") = false)
    (mode : property? (cs.atSite family.toSite) family.operandName.text (labelName item.text) tail = prop) (fits : prop.getD .ordinal = CodeRead.mask → i < 64)
    (rest : Rewrite cs path (values family.operandName.text family i (prop.getD .ordinal)) (if prop.isSome then tail.drop 2 else tail) result) :
    (cs.resolve path (family::sep::item::tail).toArray).map Array.toList = result := by
  apply (resolve_iff ..).mpr
  have ref := written (cs := cs) (tail := tail) (item := item) (unjoinedLabel name) (member_name member).1 scalar (literalLabel name) selector
  rw [mode] at ref
  apply RewriteCells.named ref (fragment_tag scope rows member fits)
  cases prop <;> simpa [(member_name member).2] using rest

/-- An unrecognized member fails before processing the suffix. -/
theorem missing {cs : Codes} {d : Vive.Source.Declaration} {f sep item : Token}
    (head : d.header.words = "codes" :: f.operandName.text :: opts) (ok : Codes.add prior d = .ok (cs.atSite f.toSite))
    (selector : sep.text = "::") (plain : labelName item.text ≠ "*")
    (scalar : tail[0]?.any (·.text == "[") = false)
    (absent : ∀ i, ¬ Has (names d.body) (labelName item.text) i) :
    (cs.resolve path (f::sep::item::tail).toArray).map Array.toList = unknown path f f.operandName.text (labelName item.text) := by
  obtain ⟨g,scope,_⟩ := family head ok
  have none_ : g.byName[labelName item.text]? = none := by
    cases read : g.byName[labelName item.text]? with
    | none => rfl
    | some i => exact (absent i ((tag head ok ..).mp (by simp [lookup,scope,read]))).elim
  apply (resolve_iff ..).mpr
  apply RewriteCells.invalid (written (unjoinedSymbol (added head ok).1.1) plain scalar (symbolLabel (added head ok).1.1) selector)
  simp [atRef,fragment,scope,plain,none_,unknown,Vive.Surface.failAt]

/-- A whole-family fragment in a membership expression denotes exactly the
    assigned tags in the declaration, including explicit decreasing tags. -/
theorem wildcard {d : Vive.Source.Declaration} {pre : List Token}
    (head : d.header.words = "codes" :: f :: opts) (ok : Codes.add prior d = .ok cs)
    (position : pre.getLast?.any (·.text == "in")) :
    ∃ form : Test, form.fits ∧ fragment cs path pre t f "*" = .ok (form.tokens t.toSite).toList ∧
      ∀ i, form.accepts i ↔ ∃ key, Has (names d.body) key i := by
  obtain ⟨_,scope,group⟩ := family head ok
  obtain ⟨form,fits,emitted,equivalent⟩ := group.membership t.toSite
  exact ⟨form,fits,by simp [fragment,scope,position,emitted],equivalent⟩

/-- The wildcard count measures the declaration even when its tags are sparse. -/
theorem cardinality {family sep star dot len : Token} (name : Grammar.Lexical.Name family.operandName.text)
    (scope : group? (cs.atSite family.toSite) family.operandName.text = some g) (rows : Group g keys)
    (selector : sep.text = "::") (all : star.text = "*") (field : dot.text = ".") (size : labelName len.text = "len")
    (rest : Rewrite cs path [token family keys.length] tail result) :
    (cs.resolve path (family::sep::star::dot::len::tail).toArray).map Array.toList = result := by
  apply (resolve_iff ..).mpr
  have ref : reference cs none family (sep::star::dot::len::tail) =
      some ⟨family.operandName.text,"*",4,.count⟩ := by
    simp [reference,atRef,label,unjoinedLabel name,literalLabel name,selector,all,field,size,
      show labelName "*" = "*" from rfl]
  apply RewriteCells.named ref (xs := [token family keys.length])
  · simp [atRef,fragment,scope,rows.length]
  · simpa using rest

/-- Keep the written family and column until the scope selects their worker. -/
theorem indexed {family sep key open_ : Token} (name : Grammar.Lexical.Name family.operandName.text)
    (selector : sep.text = "::") (start : open_.text = "[") (valid : Vive.Identifier.valid (labelName key.text) true)
    (rest : Rewrite cs path [(ColumnName.mk family.operandName.text (labelName key.text)).token family.toSite]
      (open_::tail) result) :
    (cs.resolve path (family::sep::key::open_::tail).toArray).map Array.toList = result := by
  apply (resolve_iff ..).mpr
  let col : ColumnName := ⟨family.operandName.text,labelName key.text⟩
  have ref : reference cs none family (sep::key::open_::tail) =
      some ⟨family.operandName.text,"*",2,.column col⟩ := by
    simp [reference,atRef,label,unjoinedLabel name,literalLabel name,selector,start,valid,col]
  apply RewriteCells.named ref (xs := [col.token family.toSite])
  · cases h : group? (cs.atSite family.toSite) family.operandName.text <;> simp [atRef,fragment,h]
  · simpa [col] using rest

private theorem from_field (a : CodeGroup.Attributes) (rows : List (CodeColumns.Column × Nat)) (acc : Tables)
    (lookup : (Id.run (rows.foldlM (m := Id) (fun kinds (col,j) => CodeGroup.columnKinds.choose a kinds j col) acc))[key]? =
      some kind) :
    acc[key]? = some kind ∨ ∃ p ∈ rows, p.1.field = key ∧
      p.1.numericKind?.getD (.bytes (ByteColumn.read a p.1 p.2)) = kind := by
  induction rows generalizing acc with
  | nil => exact Or.inl lookup
  | cons row rows ih =>
    obtain ⟨col,j⟩ := row
    obtain hit | ⟨p,mem,rest⟩ := ih (CodeGroup.columnKinds.choose a acc j col) lookup
    · rw [CodeGroup.columnKinds.choose,Std.HashMap.getElem?_insert] at hit
      split at hit
      · exact .inr ⟨(col,j),by simp,beq_iff_eq.mp (by assumption),Option.some.inj hit⟩
      · exact .inl hit
    · exact .inr ⟨p,List.mem_cons_of_mem _ mem,rest⟩

/-- An explicit code column uses the worker and kind of its lexical
    declaration. A byte column reads that exact schema position. -/
theorem indexed_provider {cs : Codes} {root : Token} {field : String} {read : TableRead}
    (selected : cs.indexedTable? root field = .ok (some read)) :
    ∃ group, cs.groupAt? root = some group ∧
    read.target.text = (ColumnName.mk group.family field).qualified ∧
    ∃ attrs cols, group.attributes = some attrs ∧ CodeGroup.columnIndex group.attributes = .ok cols ∧
      ∃ j, ∃ h : j < cols.size, cols[j].field = field ∧
        cols[j].numericKind?.getD (.bytes (ByteColumn.read attrs cols[j] j)) = read.kind := by
  unfold Codes.indexedTable? at selected
  obtain ⟨group,scope⟩ : ∃ g, cs.groupAt? root = some g := by
    cases h : cs.groupAt? root with
    | none => simp [h,pure,Except.pure] at selected
    | some g => exact ⟨g,rfl⟩
  refine ⟨group,scope,?_⟩
  simp only [scope,pure,Except.pure,bind,Except.bind] at selected
  cases kinds : group.columns.get.kinds.get.val with
  | error msg => simp [kinds] at selected
  | ok types =>
    cases found : types[field]? <;> simp [kinds,found] at selected
    cases selected
    refine ⟨rfl,?_⟩
    rw [group.columns.get.kinds.get.property,group.columns.get.property] at kinds
    unfold CodeGroup.columnKinds at kinds
    cases attrs : group.attributes with
    | none => simp [attrs,pure,Except.pure] at kinds; subst types; simp at found
    | some a =>
      cases read : CodeGroup.columnIndex (some a) with
      | error msg => simp [read,attrs,bind,Except.bind] at kinds
      | ok cols =>
        simp only [read,attrs,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at kinds
        subst types
        obtain empty | ⟨⟨col,j⟩,mem,name,kind⟩ := from_field a cols.toList.zipIdx {} found
        · simp at empty
        · rw [List.mem_zipIdx_iff_getElem?,Array.getElem?_toList,Array.getElem?_eq_some_iff] at mem
          change ∃ h : j < cols.size, cols[j] = col at mem
          obtain ⟨h,rfl⟩ := mem
          exact ⟨a,cols,rfl,rfl,j,h,name,kind⟩

/-- Even in a scope with a field alias or local at the generated name,
    a qualified member keeps its declared family through index parsing. -/
theorem column_owner {cs : Codes} {owner field : String} {col : ColumnName}
    (hit : CodeRead.suffix? cs owner field = some (.column col)) (c : Cursor) (s : Site) :
    let base := c.placeExpr (col.token s)
    ∃ g, cs.group? owner = some g ∧
      (tableBase? base).map (fun (root,f) => (root.text,f)) = some (g.family,some (labelName field)) ∧
      Expressions.placePath base = none := by
  unfold CodeRead.suffix? at hit
  split at hit
  · cases hit
  · obtain ⟨g,group,result⟩ := Option.bind_eq_some.mp hit
    obtain ⟨_,found,eq⟩ := Option.map_eq_some'.mp result
    cases eq
    unfold CodeGroup.column? at found
    simp only [bind,Option.bind_eq_some,pure,Option.some.injEq,←and_assoc,exists_and_right] at found
    cases found.2
    exact ⟨g,group,rfl,rfl⟩

end ViveProofs.Codes
