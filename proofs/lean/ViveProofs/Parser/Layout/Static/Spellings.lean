-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Members
import ViveProofs.Parser.Path
import ViveProofs.Grammar.ByteLiterals
import ViveProofs.Wire.Decimal

namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Frame.StaticWord (computed initializer nameOf?)
open Vive.Core.Result (bind_ok)

def NameOf (ts : Array Token) (family : Token) (operand : Array Token) :=
  ts[0]?.any (·.operandName.text == "nameof") ∧ ts[1]?.any (·.text == "(") ∧ ts.back?.any (·.text == ")") ∧
  let tokens := Frame.selectOperands ts
  ∃ c : Cursor, Path {path := "",tokens,pos := 2} family c ∧
    if tokens[c.pos]?.any (·.text == ",") then operand = tokens.extract (c.pos+1) (tokens.size-1)
    else ¬Frame.Template.adjacent tokens (c.pos-1) ∧ operand = tokens.extract c.pos (tokens.size-1)

theorem nameOf_iff : nameOf? ts = some (family,operand) ↔ NameOf ts family operand := by
  unfold nameOf? NameOf
  simp [guard,bind,Option.bind_eq_some,and_assoc,←reference_iff,←finish_iff]
  intro _ _ _
  generalize Frame.selectOperands ts = tokens
  cases Pass.finish reference {path := "",tokens,pos := 2} with
  | error => simp [Except.toOption]
  | ok p =>
    obtain ⟨n,c⟩ := p
    simp only [Except.toOption,Option.some.injEq,Except.ok.injEq,Prod.mk.injEq,and_assoc,exists_and_left,exists_eq_left']
    cases comma : tokens[c.pos]?.any (·.text == ",") <;> simp [comma]
    · rw [and_left_comm,eq_comm (b:=operand)]
    · intro _; exact eq_comm

private theorem first (xs : List (String × Nat)) (n : Nat) :
    (xs.foldr (fun row names => names.insert row.2 row.1) ({} : Std.HashMap Nat String))[n]? =
      (xs.find? (·.2 == n)).map Prod.fst := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    by_cases hit : x.2 = n <;> simp [Std.HashMap.getElem?_insert,hit,ih]

/-- The lazy index implements a first-match search even for repeated tags. -/
theorem spelling_eq (g : Frame.CodeGroup) (parse : s.toNat? = some n) :
    g.spelling? s = (g.members[n]?.filter (·.2 == n) <|> g.members.find? (·.2 == n)).map Prod.fst := by
  unfold Frame.CodeGroup.spelling?
  simp only [parse,bind,Option.some_bind,g.byValue.get.property,Frame.CodeGroup.namesByValue,
    ←Array.foldr_toList,first,Array.find?_toList]
  cases g.members[n]?.filter (·.2 == n) <;> rfl

private theorem spellingMember (g : Frame.CodeGroup) (parse : text.toNat? = some n)
    (got : g.spelling? text = some s) : (s,n) ∈ g.members.toList := by
  rw [spelling_eq g parse] at got
  have got := Option.map_eq_some.mp got
  obtain ⟨⟨a,b⟩,chosen,rfl⟩ := got
  cases h : g.members[n]?.filter (·.2 == n) with
  | none =>
    simp only [h,Option.none_orElse] at chosen
    have eq := Array.find?_some chosen
    simp only [beq_iff_eq] at eq
    subst b
    exact Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some chosen)
  | some x =>
    simp [h] at chosen
    subst x
    simp [Option.filter] at h
    split at h <;> try contradiction
    rename_i entry hit
    split at h <;> try contradiction
    cases Option.some.inj h
    rename_i correct
    cases correct
    exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hit)

/-- For validated code families the spelling lookup is the inverse of the
    name dictionary, including sparse and explicitly decreasing assignments. -/
theorem spelling_iff (g : Frame.CodeGroup) (known : Codes.Indexed g.byName g.members.toList)
    (parse : text.toNat? = some n) :
    g.spelling? text = some s ↔ g.byName[s]? = some n := by
  rw [known.get]
  refine ⟨spellingMember g parse, fun mem => ?_⟩
  cases h : g.spelling? text with
  | none =>
    rw [spelling_eq g parse] at h
    cases direct : g.members[n]?.filter (·.2 == n) <;> simp [direct] at h
    exact (h s n (Array.mem_toList_iff.mp mem) rfl).elim
  | some name =>
    have found := spellingMember g parse h
    have unique := List.pairwise_map.mp known.legal.values
    let same := fun (x y : String × Nat) => x.2 = y.2 → x.1 = y.1
    have forward : g.members.toList.Pairwise same := unique.imp fun ne eq => (ne eq).elim
    have back : g.members.toList.Pairwise (flip same) := unique.imp fun ne eq => (ne eq.symm).elim
    exact congrArg some (List.Pairwise.forall_of_forall_of_flip (fun _ _ _ => rfl) forward back found mem rfl)

/-- The dense and sparse searches both return a member with the computed tag. -/
private theorem negativeTag (n : Nat) : (toString (Int.negSucc n)).toNat? = none := by
  obtain ⟨cs, form, _⟩ := (Wire.decimal_iff (Int.negSucc n) _).mpr rfl
  rw [form]
  let s := String.mk ('-' :: cs)
  have start : Text.Suffix s 0 ('-' :: cs) := Text.Suffix.start _
  have no : ¬s.isNat := by
    intro ok
    have all_ := (Bool.and_eq_true_iff.mp ok).2
    have digit := ((start.all (i:=0) Char.isDigit).mp (by simpa [String.all,String.any] using all_)) '-' (by simp)
    contradiction
  change s.toNat? = none
  simp [String.toNat?,no]

theorem namedMember (g : Frame.CodeGroup) (n : Int)
    (got : g.spelling? (toString n) = some s) : (s,n.toNat) ∈ g.members.toList := by
  have parse : (toString n).toNat? = some n.toNat := by
    cases n with
    | ofNat x => exact (Wire.Numeral.rendered x).parse
    | negSucc x => simp [Frame.CodeGroup.spelling?,negativeTag] at got
  exact spellingMember g parse got

inductive BindingValue (books : Frame.StaticWord.Scope) (path : String)
    (ts : Array Token) (site : Site) : Int → String → Prop
  | word (plain : nameOf? ts = none) (read : NamedValue books path ts site n) :
      BindingValue books path ts site n.number (n.spelling books)
  | name (form : NameOf ts family operand) (tag : NamedValue books path operand site n)
      (loaded : books.codes.get = .ok codes) (scope : codes.groupAt? family = some g)
      (lookup : g.spelling? (toString n.number) = some text) :
      BindingValue books path ts site n.number text

theorem BindingValue.fits (h : BindingValue books path ts site n text) : ∃ r, FitsRep r n := by
  cases h with
  | word _ v | name _ v _ _ _ => exact ⟨_,v.fits⟩

theorem computed_iff :
    computed books path ts site = .ok text ↔ ∃ n, BindingValue books path ts site n text := by
  constructor
  · intro hit
    unfold computed at hit
    split at hit
    · rename_i family operand form
      obtain ⟨n,value,hit⟩ := bind_ok hit
      obtain ⟨codes,loaded,hit⟩ := bind_ok hit
      have ready : books.codes.get = .ok codes := by
        cases e : books.codes.get <;> simp [e,Except.mapError,Frame.Logical.CodeScope.atPath,failAt] at loaded ⊢
        exact loaded
      split at hit <;> try contradiction
      rename_i g scope
      split at hit <;> try contradiction
      rename_i spelling lookup
      cases hit
      exact ⟨_,.name (nameOf_iff.mp form) (named_iff.mp value) ready scope lookup⟩
    · rename_i absent
      have plain : nameOf? ts = none := by
        cases e : nameOf? ts with
        | none => rfl
        | some a => exact (absent a.1 a.2 e).elim
      obtain ⟨n,value,hit⟩ := bind_ok hit
      cases hit
      exact ⟨_,.word plain (named_iff.mp value)⟩
  · rintro ⟨n,v⟩
    cases v with
    | word plain read => simp [computed,plain,named_iff.mpr read,bind,Except.bind,pure,Except.pure]
    | name form tag loaded scope lookup =>
      simp [computed,nameOf_iff.mpr form,named_iff.mpr tag,loaded,Except.mapError,Frame.Logical.CodeScope.atPath,scope,lookup,bind,Except.bind,pure,Except.pure]

/-- A quoted initializer supplies one checked byte token. Every other
    initializer supplies a scalar or the member named by an integer tag. -/
def Initializer (books : Frame.StaticWord.Scope) (path : String) (ts : Array Token)
    (site : Site) (text : String) :=
  if ts.size == 1 && Vive.Core.ByteLiterals.quoted ts[0]!.text then
    text = ts[0]!.text ∧ ∃ bytes, Grammar.ByteLiterals.Literal text bytes
  else ∃ n, (∃ r, FitsRep r n) ∧ BindingValue books path ts site n text

theorem initializer_iff : initializer books path ts site = .ok text ↔ Initializer books path ts site text := by
  unfold initializer Initializer
  split
  · cases read : Vive.Core.ByteLiterals.decode ts[0]!.text with
    | ok bytes =>
      constructor
      · intro h; cases h
        exact ⟨rfl,_,Grammar.ByteLiterals.decode_iff.mp read⟩
      · rintro ⟨rfl,_⟩; rfl
    | error msg =>
      constructor
      · intro h; cases h
      · rintro ⟨rfl,bytes,h⟩
        have ok := (Grammar.ByteLiterals.decode_iff (bytes := bytes.toArray)).mpr h
        rw [read] at ok
        contradiction
  · rw [computed_iff]
    constructor
    · rintro ⟨n,value⟩; exact ⟨n,value.fits,value⟩
    · rintro ⟨n,_,value⟩; exact ⟨n,value⟩

end ViveProofs.Parser.Layout.Static
