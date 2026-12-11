-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Named
import ViveProofs.Parser.Family.Named.Signature
import ViveProofs.Parser.Family.Named.Range
import ViveProofs.Parser.Headers.Policy

/-! An application resolves its callee in the current environment,
    checks the template context and reads one constant per formal.
    The bindings associate corresponding positions in these lists. -/
namespace ViveProofs.Parser.Family
open Vive.Surface
open Frame (TemplateScope)
open Frame.DeclarationFamily (Use Operand bound call)

namespace Declared

def invocation (statements : Bool) := if statements then "expand" else "instantiate"

def paren (s : Cursor) := (token s).text == "("
def opening (s : Cursor) := if paren s then advance s else s

theorem opening_span : Span s (opening s) := by
  unfold opening; split
  · exact .advance
  · exact .refl

def Supplied (origin : Option Frame.RowOrigin) (params : Array Frame.TemplateFormal) (s : Cursor) (xs : List Operand) (t : Cursor) (policy := false) :=
  ∃ u, Arranged origin (paren s) params.toList (opening s) xs u policy ∧ Required (paren s) ")" u t

theorem supplied_iff : Reads (Frame.DeclarationFamily.operands params origin policy) s xs t ↔ Supplied origin params s xs t policy := by
  unfold Frame.DeclarationFamily.operands Supplied
  by_cases left : (token s).text = "("
  · simp [left,opening,paren,arranged_iff,Required,and_assoc,exists_and_left]
    constructor
    · rintro ⟨_,u,cells,close,eq,rfl⟩; exact ⟨u,cells,close,eq⟩
    · rintro ⟨u,cells,close,eq⟩; exact ⟨_,u,cells,close,eq,rfl⟩
  · have bare : ((token s).text == "(") = false := by simpa using left
    simp [left,bare,opening,paren,arranged_iff,Required,and_assoc,exists_and_left]

def requested (kind : Bool) (s : Cursor) := !kind && (token s).text == "defaults"

def lead (kind : Bool) (s : Cursor) := if requested kind s then advance s else s

def keyword (kind : Bool) (s : Cursor) := if requested kind s then ".." else invocation kind

theorem lead_span : Span s (lead kind s) := by
  unfold lead; split
  · exact .advance
  · exact .refl

def short (kind : Bool) (s : Cursor) := kind && (token s).text != "expand"

def first (kind : Bool) (s : Cursor) := if short kind s then s else advance (lead kind s)
theorem first_span : Span s (first kind s) := by
  unfold first
  split
  · exact .refl
  · exact lead_span.trans .advance

theorem afterFirst_span : Span s (advance (first kind s)) := first_span.trans .advance

def introValid (kind : Bool) (s : Cursor) := short kind s ∨ (token (lead kind s)).text = keyword kind s

theorem callHead_iff : Reads (Frame.DeclarationFamily.callHead kind) s p t ↔
    introValid kind s ∧ p = requested kind s ∧ first kind s = t := by
  unfold Frame.DeclarationFamily.callHead introValid first short lead keyword requested invocation
  cases kind
  · by_cases d : (token s).text = "defaults"
    · simp [d,and_assoc] <;> simp [and_comm]
    · have no : ((token s).text == "defaults") = false := by simp [d]
      simp [d,no,and_assoc] <;> simp [and_comm]
  · by_cases e : (token s).text = "expand" <;> simp [e,and_assoc] <;> simp [and_comm]

def Tail (policy : Bool) (s : Cursor) (mode : Option Vive.Source.ArithmeticMode) (t : Cursor)
    (declared : Option Vive.Source.ArithmeticMode) :=
  if policy then
    if (token s).text = "<eof>" then ∃ m, declared = some m ∧ some m = mode ∧ s = t
    else ∃ m, Headers.ArithmeticPolicy s m t ∧ some m = mode
  else mode = none ∧ s = t

theorem declared_mode_iff (f : Frame.DeclarationFamily) (args : List Operand) :
    f.declaredMode? args = some mode ↔ ∃ row,
      f.body.find? Frame.FamilyBody.content = some row ∧
      Frame.FamilyDirective.starts row.trim.toSubstring "defaults" ∧
      Frame.Logical.defaultsPolicy
        (Frame.Substitution.text row.trim (Frame.Substitution.environment f.names (args.map (·.text)).toArray)) = .ok mode := by
  unfold Frame.DeclarationFamily.declaredMode?
  cases h : f.body.find? Frame.FamilyBody.content with
  | none => simp
  | some row =>
    by_cases head_ : Frame.FamilyDirective.starts row.trim.toSubstring "defaults"
    · cases loaded : Frame.Logical.defaultsPolicy
          (Frame.Substitution.text row.trim (Frame.Substitution.environment f.names (args.map (·.text)).toArray)) <;>
        simp [head_,loaded,Except.toOption]
    · simp [head_]

theorem initial_from_provider (u : Use) (pending : u.family.modeUse?.isSome)
    (found : u.scope.published.definitionMode? u.family = some mode) : u.initialMode = mode := by
  cases h : u.family.modeUse? <;> simp_all [Use.initialMode,Frame.DeclarationFamily.initialMode]

theorem callMode_iff : Reads (Frame.DeclarationFamily.callMode policy family args) s m t ↔
    Tail policy s m t (family.declaredMode? args) := by
  cases policy
  · simp [Frame.DeclarationFamily.callMode,Tail,eq_comm]
  · by_cases stop : (token s).text = "<eof>"
    · cases h : family.declaredMode? args <;> simp [Frame.DeclarationFamily.callMode,Tail,stop,h,and_assoc,exists_and_left]
    · simp [Frame.DeclarationFamily.callMode,Tail,stop,Headers.arithmetic_policy_iff,and_assoc,exists_and_left]

def Arguments (origin : Option Frame.RowOrigin) (s : Cursor) (out : Use) (t : Cursor) (policy : Bool)
    (fs : TemplateScope) :=
  ∃ xs end_, Supplied origin out.family.parameters s xs end_ policy ∧
    Tail policy end_ out.after? t (out.family.declaredMode? xs) ∧ out = bound out.name out.family xs origin out.after? fs

def Application (origin : Option Frame.RowOrigin) (fs : TemplateScope) (statements : Bool)
    (s : Cursor) (out : Use) (t : Cursor) :=
  (introValid statements s ∧ Named (first statements s) (token (first statements s)).text) ∧ (token (first statements s)).text = out.name ∧
    fs.lookup? out.name = some out.family ∧ out.family.statements = statements ∧
    Arguments origin (advance (first statements s)) out t (requested statements s) fs

abbrev UseSpec := Application none

theorem call_under : Reads (call fs stmts origin) s out t ↔ Application origin fs stmts s out t := by
  unfold call Application
  simp only [reads_bind,callHead_iff,reads_identifier,and_assoc,exists_and_left,exists_eq_left',exists_eq_left]
  cases lk : fs.lookup? (token (first stmts s)).text with
  | none =>
    simp
    intro _ _ key hit
    rw [←key,lk] at hit
    cases hit
  | some f =>
    by_cases kind : f.statements = stmts
    · simp [kind,and_assoc,exists_and_left,supplied_iff,callMode_iff]
      intro _ _
      constructor
      · rintro ⟨xs,end_,src,m,tail,rfl⟩
        exact ⟨rfl,lk,kind,xs,end_,src,tail,rfl⟩
      · rintro ⟨eq,hit,_,xs,end_,src,tail,chosen⟩
        rw [←eq,lk] at hit
        cases Option.some.inj hit
        exact ⟨xs,end_,src,out.after?,tail,by simpa [eq] using chosen.symm⟩
    · simp [kind]
      intro _ _ eq hit ctx
      rw [←eq,lk] at hit
      exact (kind (congrArg Frame.DeclarationFamily.statements (Option.some.inj hit) |>.trans ctx)).elim

theorem call_iff : Reads (call fs stmts) s out t ↔ UseSpec fs stmts s out t := call_under

end Declared

end ViveProofs.Parser.Family
