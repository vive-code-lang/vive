-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Declarations.Effects
import Vive.Surface.Declarations.Functions
import ViveProofs.Grammar.Identifier

/-! Rejection rules for the complete effect reader. The rules identify
    the first offending token, diagnostic code, detail and final cursor. -/
namespace ViveProofs.Parser.Declarations.EffectDiagnostics
open Vive.Surface (Cursor Token Parse parseError syntaxError expect)
open Vive.Surface.Parser (effectName effectSet parseEffects)

structure Issue where
  token : Token
  code : String
  detail : String

def missing (w : String) (t : Token) : Issue := ⟨t,"S_SYNTAX",s!"expected {w}, found {t.text}"⟩
def malformed (t : Token) : Issue := ⟨t,"S_SYNTAX",s!"expected an effect name, found '{t.text}'"⟩
def unknown (t : Token) : Issue := ⟨t,"S_EFFECT",s!"unknown effect {t.text}"⟩
def duplicate (t : Token) : Issue := ⟨t,"S_EFFECT",s!"duplicate effect {t.text}"⟩
def repeated (t : Token) : Issue := ⟨t,"S_EFFECT","function signature has more than one effect annotation"⟩
def forbidden (t : Token) : Issue := ⟨t,"S_EFFECT","effect annotations require an ordinary function body"⟩

def Issue.message (e : Issue) (path : String) :=
  s!"{path}:{e.token.line}:{e.token.column}: {e.code}: {e.detail}"

theorem Issue.emitted (e : Issue) :
    Vive.Surface.failAt path e.token.toSite e.code e.detail = (.error (e.message path) : Except String Unit) := rfl

def Issue.fail (e : Issue) (u : Cursor) : EStateM.Result String Cursor α := .error (e.message u.path) u

inductive NameError (s : Cursor) : Issue → Prop
  | punctuation (invalid : ¬ Vive.Identifier.valid (token s).text) : NameError s (malformed (token s))
  | unrecognized (valid : Vive.Identifier.valid (token s).text) (other : (token s).text ≠ "spawn") :
      NameError s (unknown (token s))

/-- An extra name after a comma is unknown, malformed, or a
    repeated occurrence of the sole recognized grant. -/
inductive Extra (s : Cursor) : Issue → Prop
  | invalid (bad : NameError s issue) : Extra s issue
  | repeat_ (grant : (token s).text = "spawn") : Extra s (duplicate (token s))

inductive SetError (s : Cursor) : Issue → Cursor → Prop
  | start (bad : (token s).text ≠ "{") : SetError s (missing "{" (token s)) s
  | name (head : (token s).text = "{") (nonempty : (token (advance s)).text ≠ "}")
      (bad : NameError (advance s) issue) : SetError s issue (advance (advance s))
  | delimiter (head : (token s).text = "{") (grant : (token (advance s)).text = "spawn")
      (end_ : (token (advance (advance s))).text ≠ "}") (comma : (token (advance (advance s))).text ≠ ",") :
      SetError s (missing "," (token (advance (advance s)))) (advance (advance s))
  | next (head : (token s).text = "{") (grant : (token (advance s)).text = "spawn")
      (comma : (token (advance (advance s))).text = ",") (bad : Extra (advance (advance (advance s))) issue) :
      SetError s issue (advance (advance (advance (advance s))))

inductive Invalid (s : Cursor) : Issue → Cursor → Prop
  | set_ (prefix_ : (token s).text = "!") (bad : SetError (advance s) issue u) : Invalid s issue u
  | second (prefix_ : (token s).text = "!") (set_ : EffectSet (advance s) xs u)
      (again : (token u).text = "!") : Invalid s (repeated (token u)) u

private theorem name_or_error (s : Cursor) : (token s).text = "spawn" ∨ ∃ issue, NameError s issue := by
  by_cases grant : (token s).text = "spawn"
  · exact .inl grant
  by_cases valid : Vive.Identifier.valid (token s).text
  · exact .inr ⟨_,.unrecognized valid grant⟩
  · exact .inr ⟨_,.punctuation valid⟩

private theorem set_or_error (s : Cursor) : (∃ xs u, EffectSet s xs u) ∨ ∃ issue u, SetError s issue u := by
  by_cases head : (token s).text = "{"
  case neg => exact .inr ⟨_,_,.start head⟩
  by_cases empty : (token (advance s)).text = "}"
  · exact .inl ⟨_,_,.empty head empty⟩
  rcases name_or_error (advance s) with grant | ⟨_,bad⟩
  · by_cases end_ : (token (advance (advance s))).text = "}"
    · exact .inl ⟨_,_,.grant head grant end_⟩
    by_cases comma : (token (advance (advance s))).text = ","
    case neg => exact .inr ⟨_,_,.delimiter head grant end_ comma⟩
    rcases name_or_error (advance (advance (advance s))) with again | ⟨_,bad⟩
    · exact .inr ⟨_,_,.next head grant comma (.repeat_ again)⟩
    · exact .inr ⟨_,_,.next head grant comma (.invalid bad)⟩
  · exact .inr ⟨_,_,.name head empty bad⟩

theorem outcome (s : Cursor) : (∃ val u, Effects s val u) ∨ ∃ issue u, Invalid s issue u := by
  by_cases head : (token s).text = "!"
  case neg => exact .inl ⟨_,_,.absent head⟩
  rcases set_or_error (advance s) with ⟨xs,t,read⟩ | ⟨_,_,bad⟩
  · by_cases repeated : (token t).text = "!"
    · exact .inr ⟨_,_,.second head read repeated⟩
    cases read with
    | empty start close => exact .inl ⟨_,_,.empty head start close repeated⟩
    | grant start name close => exact .inl ⟨_,_,.spawn head start name close repeated⟩
  · exact .inr ⟨_,_,.set_ head bad⟩

private theorem found (h : (token s).text = "spawn") : effectName s = .ok (token s) (advance s) :=
  effect_name_iff.mpr ⟨h,rfl,rfl⟩

private theorem expected (h : (token s).text = w) : expect w s = .ok () (advance s) := reads_expect.mpr ⟨h,rfl⟩

private theorem absent (h : (token s).text ≠ w) : expect w s = (missing w (token s)).fail s := by
  simp [expect,bind,EStateM.bind,pure,EStateM.pure,accept_eq,h]
  rfl

theorem NameError.issued (bad : NameError s issue) : effectName s = issue.fail (advance s) := by
  cases bad with
  | punctuation invalid =>
    have ne : (token s).text ≠ "spawn" := fun eq => invalid (eq.symm ▸ ((Grammar.Lexical.name_iff "spawn").mpr (by
      simp [Grammar.Lexical.Name,Grammar.Lexical.Initial,Grammar.Lexical.Subsequent] <;> decide)))
    simp [effectName,bind,EStateM.bind,pure,EStateM.pure,ne,invalid]
    rfl
  | unrecognized valid other =>
    simp [effectName,bind,EStateM.bind,pure,EStateM.pure,valid,other]
    rfl

theorem SetError.issued (bad : SetError s issue u) : effectSet s = issue.fail u := by
  cases bad with
  | start no => simp [effectSet,bind,EStateM.bind,pure,EStateM.pure,absent no,Issue.fail]
  | name head no bad => simp [effectSet,bind,EStateM.bind,pure,EStateM.pure,expected head,accept_eq,no,bad.issued,Issue.fail]
  | delimiter head grant end_ comma =>
    simp [effectSet,bind,EStateM.bind,pure,EStateM.pure,expected head,found grant,accept_eq,grant,end_,absent comma,Issue.fail]
  | next head grant comma bad =>
    simp [effectSet,bind,EStateM.bind,pure,EStateM.pure,expected head,found grant,accept_eq,grant,comma,expected comma]
    cases bad with
    | invalid e => simp [e.issued,Issue.fail]
    | repeat_ h => rw [found h]; rfl

theorem Invalid.issued (invalid : Invalid s issue u) : parseEffects s = issue.fail u := by
  cases invalid with
  | set_ head bad => simp [parseEffects,bind,EStateM.bind,pure,EStateM.pure,accept_eq,head,bad.issued,Issue.fail]
  | second head set_ again =>
    have read : effectSet (advance s) = .ok _ u := effect_set_iff.mpr set_
    simp [parseEffects,bind,EStateM.bind,pure,EStateM.pure,accept_eq,head,read,again]
    rfl

/-- The grammar-level fault precisely describes every rejected annotation. -/
theorem diagnostic_iff : parseEffects s = .error msg u ↔ ∃ issue, Invalid s issue u ∧ issue.message u.path = msg := by
  constructor
  · intro err
    rcases outcome s with ⟨xs,t,ok⟩|⟨issue,t,bad⟩
    · have done_ : parseEffects s = .ok xs t := effects_iff.mpr ok
      rw [done_] at err
      cases err
    obtain ⟨eq,rfl⟩ := EStateM.Result.error.inj (bad.issued.symm.trans err)
    exact ⟨issue,bad,eq⟩
  · rintro ⟨issue,bad,rfl⟩
    exact bad.issued

open Vive.Surface.Parser (parseParams resultContract checkTemplate signature)

/-- An annotated declaration whose following token indicates a provider or
    a bodyless signature fails at the annotation's opening exclamation. -/
theorem body_required (role : role_ ≠ Vive.Surface.ModuleRole.interface)
    (params : Reads (parseParams pub) s ps first) (result_ : Reads (resultContract pub role_ binders ps) first ret second)
    (template : Reads (checkTemplate binders ps ret) second () at_) (bounds : Effects at_ (some grants) tail)
    (stub : (token tail).text = "=" ∨ (token tail).text = ";") :
    signature pub role_ binders s = (forbidden (token at_)).fail tail := by
  have bound := effects_iff.mpr bounds
  unfold Reads at params result_ template bound
  have ne : (role_ == .interface) = false := by cases role_ <;> first | contradiction | rfl
  rcases stub with e|e <;> simp [signature,bind,EStateM.bind,pure,EStateM.pure,params,result_,template,bound,ne,bne,e] <;> rfl

end ViveProofs.Parser.Declarations.EffectDiagnostics
