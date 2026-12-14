-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Subset
import Vive.Surface.Frame.CodeNames.Data
import Vive.Surface.Frame.Expressions.Place

/-! Qualified reads, owning columns and whole-family membership. -/
namespace ViveProofs.Codes
open Vive.Surface.Frame
open Vive.Source (labelName)
open Vive.Surface (Token ColumnName Cursor Site)

/-- A literal uses the defining file unless this invocation has
    issued the same kind of declaration. -/
theorem defining_scope (cs : Codes) (site : Site) (name : String)
    (scope : cs.definition? site = some owner) :
    (cs.atSite site).group? name = (if cs.sibling (cs.owner? site) (·.codes) name then cs.group? name else owner.codes[name]?.bind cs.provider?) ∧
    (cs.atSite site).namedRows? name = (if cs.sibling (cs.owner? site) (·.tables) name then cs.namedRows? name else owner.tables[name]?.bind cs.providerRows?) := by
  simp [Codes.atSite,scope,Codes.inDefinition,Vive.Surface.Frame.Codes.group?,Codes.namedRows?,NamedRows.merge?]

/-- A cell leaves a known provider only for an earlier catalog
    from this same invocation. -/
theorem label_caller_iff (cs : Codes) (owner : ModuleSite) (before : Nat) (name : String)
    (provider : cs.declaration? owner.file = some ns) :
    cs.labelReader (some owner) (some before) name = none ↔
      ∃ i src, owner.instance? = some i ∧ cs.issued.get.codes[name]? = some src ∧
        src.call = (owner.file,i) ∧ src.line < before := by
  cases inst : owner.instance? <;> cases known : cs.issued.get.codes[name]? <;>
    simp [Codes.labelReader,provider,Codes.sibling,Vive.Source.Issuers.owns,inst,known]

/-- Only the owning dictionary supplies a declared column. A method
    call after a qualified ordinal has its usual receiver. -/
def property? (codes : Codes) (f key : String) (tail : List Token) : Option CodeRead :=
  if tail[0]?.any (·.text == ".") && !tail[2]?.any (·.text == "(") && Vive.Identifier.valid key true
  then tail[1]?.bind fun t => CodeRead.suffix? codes f t.text else none

def values (t : Token) (i : Nat) : CodeRead → List Token
  | .ordinal => [token t i]
  | .mask => [token t (1 <<< i)]
  | .column table => [table.token t.toSite,t.toSite.token "[",token t i,t.toSite.token "]"]

private theorem written {family sep item : Token} (plain : CodeLabel.joined? family.operandName.text (cs.atSite family.toSite) = none)
    (resolved : labelName family.operandName.text = family.operandName.text) (selector : sep.text = "::") :
    let prop := property? (cs.atSite family.toSite) family.operandName.text (labelName item.text) tail
    reference cs none family (sep::item::tail) =
      some ⟨family.operandName.text,labelName item.text,if prop.isSome then 4 else 2,prop.getD .ordinal⟩ := by
  simp [property?,reference,atRef,label,plain,resolved,selector]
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
    fragment cs path pre t f key read = .ok (values t i read) := by
  have value := rows.member_iff.mpr hit
  cases read <;> simp_all [fragment,member_name hit,values]

/-- Substitution of any qualified read follows the source family's
    numbering, including when another family assigns the same ordinal. -/
theorem substitute {family sep item : Token} (name : Grammar.Lexical.Name family.operandName.text)
    (scope : group? (cs.atSite family.toSite) family.operandName.text = some g) (rows : Group g keys)
    (selector : sep.text = "::") (member : Has keys (labelName item.text) i)
    (mode : property? (cs.atSite family.toSite) family.operandName.text (labelName item.text) tail = prop) (fits : prop.getD .ordinal = CodeRead.mask → i < 64)
    (rest : Rewrite cs path (values family i (prop.getD .ordinal)) (if prop.isSome then tail.drop 2 else tail) result) :
    (cs.resolve path (family::sep::item::tail).toArray).map Array.toList = result := by
  apply (resolve_iff ..).mpr
  have ref := written (cs := cs) (tail := tail) (item := item) (unjoinedLabel name) (literalLabel name) selector
  rw [mode] at ref
  apply RewriteCells.named ref (fragment_tag scope rows member fits)
  cases prop <;> simpa [(member_name member).2] using rest

/-- An unrecognized member fails before processing the suffix. -/
theorem missing {cs : Codes} {d : Vive.Source.Declaration} {f sep item : Token}
    (head : d.header.words = "codes" :: f.operandName.text :: opts) (ok : Codes.add prior d = .ok (cs.atSite f.toSite))
    (selector : sep.text = "::") (plain : labelName item.text ≠ "*")
    (absent : ∀ i, ¬ Has (names d.body) (labelName item.text) i) :
    (cs.resolve path (f::sep::item::tail).toArray).map Array.toList = unknown path f f.operandName.text (labelName item.text) := by
  obtain ⟨g,scope,_⟩ := family head ok
  have none_ : g.byName[labelName item.text]? = none := by
    cases read : g.byName[labelName item.text]? with
    | none => rfl
    | some i => exact (absent i ((tag head ok ..).mp (by simp [lookup,scope,read]))).elim
  apply (resolve_iff ..).mpr
  apply RewriteCells.invalid (written (unjoinedSymbol (added head ok).1.1) (symbolLabel (added head ok).1.1) selector)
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
