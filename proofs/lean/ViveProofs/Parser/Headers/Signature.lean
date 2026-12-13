-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Except
import ViveProofs.Parser.Headers.Substitution
import ViveProofs.Parser.Headers.Defaults

/-! A reusable named signature carries the checked portion after
    the name and before the sentinel. It introduces no expression. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface (Site Token Cursor validName lex)
open Vive.Surface.Frame (PlaceTypes)
open Vive.Surface.Frame.Logical (Header Signatures headerCursor readSignature checkSignature signature signatureTokens)

def label (ts : Array Token) := ts[1]?.getD ts.back!
def parametersOf (ts : Array Token) := ts.extract 2 (ts.size-1)

def SignatureOnly (path : String) (defaults : PlaceTypes) (ts : Array Token) (h : Header)
    (typeName? : Option (Site → String → String) := none) :=
  ∃ t, Procedure false none defaults (headerCursor path ts typeName?) h t ∧ t.pos = t.tokens.size

theorem readSignature_iff : readSignature path ts defaults types? = .ok h ↔ SignatureOnly path defaults ts h types? := by
  simp only [readSignature,SignatureOnly,except_bind_ok_iff,Prod.exists,finish_iff,parseHeader_iff]
  constructor
  · rintro ⟨a,t,read,result⟩
    by_cases last : t.pos = t.tokens.size
    · simp [last,pure,Except.pure,bind,Except.bind] at result
      exact ⟨t,result ▸ read,last⟩
    · simp [last,Vive.Surface.failAt,bind,Except.bind] at result
  · rintro ⟨t,read,last⟩
    exact ⟨h,t,read,by simp [last,pure,Except.pure,bind,Except.bind]⟩

theorem SignatureOnly.plain (read : SignatureOnly path defaults ts h types?) : h.expression = #[] := by
  obtain ⟨_,⟨_,_,body⟩,last⟩ := read
  cases body with
  | physical _ _ states => cases states; rfl
  | places _ _ slots =>
    obtain ⟨_,_,_,_,tail⟩ := slots
    cases tail with
    | end_ _ => rfl
    | expression _ =>
      simp only [advance] at last
      simp [assembly,last]

def Template (path : String) (defaults : PlaceTypes) (ts : Array Token) (out : String × Array Token) :=
  validName (label ts).text ∧ ∃ h,
    SignatureOnly path defaults ts h ∧ ((label ts).text,parametersOf ts) = out

def Reusable (path : String) (line : Nat) (text : String) (defaults : PlaceTypes) (table : Signatures)
    (out : String × Array Token) :=
  ∃ ts, Scanned path line text ts ∧ ∃ expanded, Grouped table defaults ts expanded ∧ Template path defaults expanded out

private theorem checked (m : Except String α) (answer : β) :
    (do discard m; return answer) = .ok out ↔ ∃ a, m = .ok a ∧ answer = out := by
  cases m with
  | ok a =>
    constructor
    · intro h; exact ⟨a,rfl,Except.ok.inj h⟩
    · rintro ⟨_,_,rfl⟩; rfl
  | error e =>
    constructor
    · intro h; cases h
    · rintro ⟨_,no,_⟩; cases no

private theorem template_iff :
    checkSignature path ts defaults = .ok out ↔ Template path defaults ts out := by
  unfold checkSignature Vive.Surface.Frame.Logical.signatureHeader Template
  unfold label parametersOf
  by_cases valid : validName (ts[1]?.getD ts.back!).text
  · simp only [valid,↓reduceIte,true_and,pure_bind,checked,readSignature_iff]
  · simp [valid,Vive.Surface.failAt,bind,Except.bind]

theorem reusable_iff :
    signature path line text defaults table = .ok out ↔ Reusable path line text defaults table out := by
  simp only [signature, signatureTokens, except_bind_ok_iff, Grammar.Lexer.lex_ok_iff,
    Reusable, Scanned, grouped_iff, template_iff]

theorem Template.valid (h : Template path defaults ts pair) : validName pair.1 := by
  obtain ⟨v,_,_,rfl⟩ := h
  exact v

theorem Reusable.unique (a : Reusable path line text defaults table x) (b : Reusable path line text defaults table y) : x = y :=
  Except.ok.inj ((reusable_iff.mpr a).symm.trans (reusable_iff.mpr b))

open Vive.Surface.Frame (PublishedInputs)
open Vive.Surface.Frame.Logical (publishInputs)
open Vive.Surface.Frame.Logical.InputGroup (eligible)

private theorem checkedInputs_iff : PublishedInputs.check ps = .ok inputs ↔ ps = inputs.val := by
  unfold PublishedInputs.check
  constructor
  · split
    · intro eq; exact congrArg Subtype.val (Except.ok.inj eq)
    · intro eq; cases eq
  · rintro rfl
    simp [inputs.property]

open Vive.Surface.Frame (HeaderScope)
open Vive.Surface.Frame.Logical (publicKey publicGroup Parameter)

def Installed (s : HeaderScope) (name : Token) (sig : Array Token) (h : Header) (out : HeaderScope) :=
  if eligible sig then ∃ ps : PublishedInputs, h.inputs = ps.val ∧
    {s with signatures := s.signatures.insert name.text {tokens := publicGroup name},
            defaults.groups.own := s.defaults.groups.own.insert (publicKey name.text) ps} = out
  else
    let names := (h.inputs ++ h.outputs).map Parameter.name ++ h.failure
    {s with signatures := s.signatures.insert name.text {tokens := sig,defaults := s.defaults,names}} = out

theorem installed_iff : Vive.Surface.Frame.Logical.HeaderScope.define s n sig h = .ok out ↔ Installed s n sig h out := by
  unfold Vive.Surface.Frame.Logical.HeaderScope.define Installed
  split <;> simp [except_bind_ok_iff,checkedInputs_iff,pure,Except.pure]

/-- A named declaration checks its entire contract and retains the
    inputs or the roles supplied under the declaration's defaults. -/
def ScopeUpdate (s : HeaderScope) (path : String) (ts : Array Token) (out : HeaderScope)
    (typeName? : Option (Site → String → String) := none) :=
  if Direct.word ts 1 = some ":" ∨ Direct.word ts 1 = some "edit" ∧ Direct.word ts 2 = some ":" then
    ∃ d t, SignatureDefaults s.defaults {path,tokens := ts,typeName?} d t ∧ {s with defaults := d} = out
  else
    ∃ expanded, Grouped s.signatures s.defaults ts expanded ∧ validName (label expanded).text ∧
      ∃ h, SignatureOnly path s.defaults expanded h typeName? ∧ ¬s.signatures.contains (label expanded).text ∧
        Installed s (label expanded) (parametersOf expanded) h out

theorem scope_iff : Vive.Surface.Frame.Logical.signatureScope s path ts types? = .ok out ↔ ScopeUpdate s path ts out types? := by
  unfold Vive.Surface.Frame.Logical.signatureScope Vive.Surface.Frame.Logical.isDefaults ScopeUpdate
  simp only [Bool.or_eq_true,Bool.and_eq_true,Direct.word_test]
  split
  · simp [except_bind_ok_iff,Prod.exists,finish_iff,signature_defaults_iff,pure,Except.pure,Except.ok.injEq]
  · simp only [pure_bind,except_bind_ok_iff,grouped_iff]
    refine exists_congr fun expanded => and_congr_right fun _ => ?_
    unfold Vive.Surface.Frame.Logical.signatureHeader label parametersOf
    cases valid : validName (expanded[1]?.getD expanded.back!).text <;>
      cases used : s.signatures.contains (expanded[1]?.getD expanded.back!).text <;>
      simp [valid,used,Vive.Surface.failAt,readSignature_iff,installed_iff,pure,Except.pure,bind,Except.bind]

/-- The declaring scope resolves new inputs and preserves each input
    already bound by an earlier public declaration. -/
def Published (path : String) (ts : Array Token) (defaults : PlaceTypes) (resolve : String → String) (out : PublishedInputs)
    (typeName? : Option (Site → String → String) := none) :=
  eligible (parametersOf ts) ∧ ∃ h, SignatureOnly path defaults ts h typeName? ∧
    (h.inputs.map fun p => if p.captured then p else {p with ty := resolve p.ty, captured := true}) = out.val

theorem publishInputs_iff : publishInputs path ts defaults resolve types? = .ok out ↔ Published path ts defaults resolve out types? := by
  unfold publishInputs Published parametersOf
  cases eligible (ts.extract 2 (ts.size - 1)) <;>
    simp [except_bind_ok_iff,readSignature_iff,checkedInputs_iff,Vive.Surface.failAt]

open Vive.Surface.Frame.Logical (SignatureTemplate argumentStart signatureAt headerDefaults)
open Std (HashMap HashSet)

def role (d : PlaceTypes) (name : String) :=
  (d.lookup name, d.editInputs.contains name, d.inputOpenings[name]?)

/-- A whole signature supplies exactly the roles of its declared names.
    Any additional result still sees the surrounding declaration group. -/
theorem signature_role (sig : SignatureTemplate) (caller : PlaceTypes) (n : String) :
    role (sig.bind caller) n =
      if n ∈ sig.names ∧ (sig.defaults.lookup n).isSome then role sig.defaults n else role caller n := by
  unfold SignatureTemplate.bind
  generalize sig.names = names
  induction names generalizing caller with
  | nil => simp
  | cons name names ih =>
    rw [List.foldl_cons,ih]
    simp only [List.mem_cons]
    by_cases later : n ∈ names ∧ (sig.defaults.lookup n).isSome
    · simp [later.1,later.2]
    rw [if_neg later]
    by_cases same : n = name
    · subst name
      cases selected : sig.defaults.lookup n with
      | none => simp
      | some ty =>
        cases edit : sig.defaults.editInputs.contains n <;>
        cases opening : sig.defaults.inputOpenings[n]? <;>
          simpa [role,edit,opening,PlaceTypes.lookup,HashMap.getElem?_erase] using selected.symm
    · simp only [same,false_or,if_neg later]
      cases sig.defaults.lookup name with
      | none => rfl
      | some ty =>
        cases sig.defaults.editInputs.contains name <;>
        cases sig.defaults.inputOpenings[name]? <;>
          simp [role,PlaceTypes.lookup,HashMap.getElem?_erase,HashMap.getElem?_insert,
            HashSet.contains_insert,HashSet.contains_erase,Ne.symm same]

/-- Following the procedure’s named contract selects its declaration and keeps the other roles. -/
theorem selected_role (ts : Array Token) (table : Signatures) (caller : PlaceTypes)
    (sig : SignatureTemplate) (mark : Direct.word ts (argumentStart ts) = some ":")
    (selected : table[(signatureAt ts (argumentStart ts + 1)).1.text]? = some sig) :
    role (headerDefaults ts table caller) n =
      if n ∈ sig.names ∧ (sig.defaults.lookup n).isSome then role sig.defaults n else role caller n := by
  have present : table.isEmpty = false :=
    Std.TreeMap.isEmpty_eq_false_of_contains (a := (signatureAt ts (argumentStart ts + 1)).1.text) <| by
      simp [Std.TreeMap.contains_eq_isSome_getElem?,selected]
  simp [Id.run,headerDefaults,Direct.word_test,mark,present,selected,signature_role]

end ViveProofs.Parser.Headers
