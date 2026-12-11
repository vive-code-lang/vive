-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Subset
import Vive.Surface.Frame.CodeNames.Data
import Vive.Surface.Frame.Expressions.Place

/-! Qualified reads, membership and regular spelling indices. -/
namespace ViveProofs.Codes
open Vive.Surface.Frame
open Vive.Surface (Token ColumnName Cursor Site)

/-- Only the owning dictionary supplies a declared column. A method
    call after a qualified ordinal has its usual receiver. -/
def property? (codes : Codes) (f key : String) (tail : List Token) : Option CodeRead :=
  if tail[0]?.any (·.text == ".") && !tail[2]?.any (·.text == "(") && Vive.Identifier.valid key
  then tail[1]?.bind fun t => CodeRead.suffix? codes f t.text else none

def values (t : Token) (i : Nat) : CodeRead → List Token
  | .ordinal => [token t i]
  | .mask => [token t (1 <<< i)]
  | .column table => [table.token t.toSite,t.toSite.token "[",token t i,t.toSite.token "]"]

private theorem written {family sep colon item : Token} (plain : CodeLabel.joined? family.text cs = none)
    (syntax₁ : sep.text = ":") (syntax₂ : colon.text = ":") :
    let prop := property? cs family.text item.text tail
    reference cs none family (sep::colon::item::tail) =
      some ⟨family.text,item.text,if prop.isSome then 5 else 3,prop.getD .ordinal⟩ := by
  simp [property?,reference,label,plain,syntax₁,syntax₂]
  split
  · cases tail[1]?.bind (fun t => CodeRead.suffix? cs family.text t.text) <;> simp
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
theorem substitute {family sep colon item : Token} (name : Grammar.Lexical.Name family.text)
    (scope : group? cs family.text = some g) (rows : Group g keys)
    (syntax₁ : sep.text = ":") (syntax₂ : colon.text = ":") (member : Has keys item.text i)
    (mode : property? cs family.text item.text tail = prop) (fits : prop.getD .ordinal = CodeRead.mask → i < 64)
    (rest : Rewrite cs path (values family i (prop.getD .ordinal)) (if prop.isSome then tail.drop 2 else tail) result) :
    (cs.resolve path (family::sep::colon::item::tail).toArray).map Array.toList = result := by
  apply (resolve_iff ..).mpr
  have ref := written (cs := cs) (tail := tail) (item := item) (unjoinedLabel name) syntax₁ syntax₂
  rw [mode] at ref
  apply RewriteCells.named ref (fragment_tag scope rows member fits)
  cases prop <;> simpa [(member_name member).2] using rest

/-- An unrecognized member fails before processing the suffix. -/
theorem missing {d : Vive.Source.Declaration} {f sep colon item : Token}
    (head : d.header.words = "codes" :: f.text :: opts) (ok : Codes.add prior d = .ok cs)
    (syntax₁ : sep.text = ":") (syntax₂ : colon.text = ":") (plain : item.text ≠ "*")
    (absent : ∀ i, ¬ Has (names d.body) item.text i) :
    (cs.resolve path (f::sep::colon::item::tail).toArray).map Array.toList = unknown path f f.text item.text := by
  obtain ⟨g,scope,_⟩ := family head ok
  have none_ : g.byName[item.text]? = none := by
    cases read : g.byName[item.text]? with
    | none => rfl
    | some i => exact (absent i ((tag head ok ..).mp (by simp [lookup,scope,read]))).elim
  apply (resolve_iff ..).mpr
  apply RewriteCells.invalid (written (unjoinedLabel (added head ok).1.1) syntax₁ syntax₂)
  simp [fragment,scope,plain,none_,unknown,Vive.Surface.failAt]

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
      (tableBase? base).map (fun (root,f) => (root.text,f)) = some (g.family,some field) ∧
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

/-- Every offset up to the pool limit fits its
    little-endian load, including a final offset exactly at a width boundary. -/
theorem index_layout {stop n : Nat} (fits : stop < 2 ^ 64) (bound_ : n ≤ stop) :
    let fmt := BytePool.layoutFor stop
    !fmt.bigEndian ∧ n < 2 ^ (8 * fmt.bytes) := by
  unfold BytePool.layoutFor
  split <;> try (split <;> try split)
  all_goals simp [Vive.Core.ByteLayout.bigEndian, Vive.Core.ByteLayout.bytes]; omega

/-- The entire sorted vocabulary follows the proposed progression. -/
theorem regular_iff (rows : Array (String × Nat)) (first step : Nat) :
    NameIndex.regular rows first step ↔
      ∀ i < rows.size, rows[i]!.2 = first + i * step := by
  unfold NameIndex.regular
  generalize rows.size = n
  induction n with
  | zero => simp [NameIndex.regular.go]
  | succ n ih =>
    simp only [NameIndex.regular.go, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · rintro ⟨last,row⟩ i bound
      if final : i = n then simpa [final] using last
      else exact row i (by omega)
    · intro row
      exact ⟨row _ (by omega),fun i h => row i (by omega)⟩

/-- For a regular vocabulary, word subtraction and exact division
    recover the index of each declared tag despite wrapping. -/
theorem index_stride {rows : Array (String × Nat)} {tag first step : UInt64}
    (regular : NameIndex.regular rows first.toNat step.toNat) (stride : step ≠ 0)
    (bound_ : i < rows.size) (key : rows[i]!.2 < 2^64) :
    let distance := tag - first
    (distance / step).toNat = i ∧ distance % step = 0 ↔ tag.toNat = rows[i]!.2 := by
  rw [(regular_iff ..).mp regular i bound_] at key ⊢
  have positive : 0 < step.toNat :=
    Nat.pos_of_ne_zero (fun eq => stride (UInt64.toNat_inj.mp (by simpa using eq)))
  let d := (tag - first).toNat
  have cancel : d = i * step.toNat ↔ tag.toNat = first.toNat + i * step.toNat := by
    unfold d
    rw [UInt64.toNat_sub]
    have := tag.toNat_lt
    omega
  dsimp only
  rw [←UInt64.toNat_inj,UInt64.toNat_zero,UInt64.toNat_mod,UInt64.toNat_div,←cancel]
  change d / step.toNat = i ∧ d % step.toNat = 0 ↔ d = i * step.toNat
  constructor
  · rintro ⟨quot,rem⟩
    have same := Nat.mod_add_div d step.toNat
    rw [quot,rem,Nat.zero_add,Nat.mul_comm] at same
    exact same.symm
  · intro eq
    rw [eq]
    simp [positive]

/-- Passing both emitted tests is equivalent to membership. Neither
    a hole nor a value below the first tag can pass. -/
theorem accepts_tag {rows : Array (String × Nat)} {tag first step : UInt64}
    (regular : NameIndex.regular rows first.toNat step.toNat) (stride : step ≠ 0)
    (keys : ∀ i < rows.size, rows[i]!.2 < 2^64) :
    let distance := tag - first
    (distance / step).toNat < rows.size ∧ distance % step = 0 ↔
      ∃ i < rows.size, tag.toNat = rows[i]!.2 := by
  constructor
  · rintro ⟨bound_,exact_⟩
    exact ⟨_,bound_,(index_stride regular stride bound_ (keys _ bound_)).mp ⟨rfl,exact_⟩⟩
  · rintro ⟨i,bound_,tag_⟩
    obtain ⟨rfl,exact_⟩ := (index_stride regular stride bound_ (keys i bound_)).mpr tag_
    exact ⟨bound_,exact_⟩

end ViveProofs.Codes
