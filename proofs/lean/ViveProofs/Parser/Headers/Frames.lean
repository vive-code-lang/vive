-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Frames
import ViveProofs.Parser.Headers.Permissions
import ViveProofs.Parser.Headers.Projection
import ViveProofs.Parser.Headers.States
import ViveProofs.Parser.Frames.Procedure

/-! Both forms of a logical header produce a checked Core signature.
    A named frame defaults omitted completion clauses to inheritance.
    The per-place form enriches the Core signature with the authored
    permissions and retains the exact expression after the equals sign. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface (Token Cursor)
open Vive.Surface.Frame (PlaceTypes anonymousResult)
open Vive.Surface.Frame.Logical (Header Ports Schema sourceDeclaration stateClause stateHeader expressionTail portHeader)
open Vive.Source (Signature)
open CoreSyntax.Header (signature_iff)
open Frames (lift_iff)

def Clause (kw : String) (s : Cursor) (states : List String) (t : Cursor) :=
  if (token s).text = kw then States (advance s) states t else states = ["="] ∧ s = t

theorem clause_iff : Reads (stateClause kw) s xs t ↔ Clause kw s xs t := by
  unfold Clause
  split <;> simp_all [stateClause,accept_bind,states_iff,eq_comm]

theorem Clause.span (h : Clause kw s xs t) : Span s t := by
  unfold Clause at h
  split at h
  · exact Span.advance.trans h.span
  · rw [←h.2]; exact .refl

def schemaWords (ins success error : List String) := ["in"] ++ ins ++ ["ok"] ++ success ++ ["err"] ++ error

inductive Branded (file : Option String) (site : Token) (vis : List String) (name : String) (cold : Bool)
    (s : Cursor) : Header → Cursor → Prop
  | declared (entry : States s ins u) (close : (token u).text = ")")
      (success : Clause "->" (advance u) ok v) (failure : Clause "!" v err w)
      (end_ : (token w).text = "<eof>") (sig : CoreSyntax.Header.Frame (schemaWords ins ok err) f) :
      Branded file site vis name cold s
        { declaration := sourceDeclaration file site vis name cold (schemaWords ins ok err) f,
          outputs := [], failure := [], inputs := [], expression := #[] } (advance w)

theorem branded_iff : Reads (stateHeader file site vis name cold) s h t ↔ Branded file site vis name cold s h t := by
  simp only [stateHeader,reads_bind,states_iff,reads_expect,clause_iff,reads_pure,lift_iff,signature_iff,
    and_assoc,exists_and_left,exists_eq_left']
  constructor
  · rintro ⟨_,_,entry,close,_,_,_,yes,_,_,no,eof,_,_,sig,rfl,rfl⟩
    exact .declared entry close yes no eof sig
  · rintro ⟨entry,close,yes,no,eof,sig⟩
    exact ⟨_,_,entry,close,(),_,_,yes,_,_,no,eof,(),_,sig,rfl,rfl⟩

theorem Branded.span (h : Branded file site vis name cold s obj t) : Span s t := by
  obtain ⟨entry,_,yes,no,_⟩ := h
  exact (((entry.span.trans .advance).trans yes.span).trans no.span).trans .advance

inductive Tail (s : Cursor) : Array Token → Cursor → Prop
  | end_ (kw : (token s).text = "<eof>") : Tail s #[] (advance s)
  | expression (op : (token s).text = "=" ∨ (token s).text = "=>") : Tail s (s.tokens.extract (s.pos+1) (s.tokens.size-1)) (advance s)

theorem tail_iff : Reads expressionTail s expr t ↔ Tail s expr t := by
  by_cases op : (token s).text = "=" ∨ (token s).text = "=>"
  · simp [expressionTail,op,and_assoc,exists_and_left]
    constructor
    · rintro ⟨rfl,rfl⟩; exact .expression op
    · intro h
      cases h with
      | end_ eof => simp [eof] at op
      | expression _ => exact ⟨rfl,rfl⟩
  · simp [expressionTail,op,and_assoc,exists_and_left]
    constructor
    · rintro ⟨eof,rfl,rfl⟩; exact .end_ eof
    · intro h
      cases h with
      | end_ eof => exact ⟨eof,rfl,rfl⟩
      | expression h => contradiction

theorem Tail.span (h : Tail s expr t) : Span s t := by cases h <;> exact .advance

def assembly (file : Option String) (site : Token) (vis : List String) (name : String) (cold : Bool)
    (d : PlaceTypes) (ps : Ports) (frame : Signature) (expr : Array Token) : Header :=
  let schema := ps.schema d
  {declaration := sourceDeclaration file site vis name cold schema.words (schema.enrich frame),
   inputs := ps.declared.filter (·.mode != "out"), outputs := ps.outputs,
   failure := ps.failure.map Prod.fst, expression := expr}

/-- An anonymous result extends only the success exit. All authored
    parameter and refusal places have the ordinary physical grammar. -/
def PortFrame (s : Schema) (frame : Signature) :=
  match s.added with
  | [] => CoreSyntax.Header.Frame s.words frame
  | p :: rest =>
    if p.name = anonymousResult then
      ∃ sig, CoreSyntax.Header.Frame ({s with added := rest, outputs := []} : Schema).words sig ∧
        {sig with
          entry := sig.entry.insertIdx s.declared.length (.slot {name := p.name, type := some (s.annotation p), live := false}),
          ok := {sig.ok with fields := sig.ok.fields ++ [p.name]}} = frame
    else CoreSyntax.Header.Frame s.words frame

theorem portFrame_iff : Schema.frame s s.words = .ok f ↔ PortFrame s f := by
  cases h : s.added with
  | nil => simp [Schema.frame,PortFrame,h,signature_iff]
  | cons p rest =>
    by_cases a : p.name = anonymousResult
    · simp only [Schema.frame,PortFrame,h,a,beq_iff_eq,↓reduceIte,
        CoreSyntax.Header.bind_iff,signature_iff,pure,Except.pure,Except.ok.injEq]
    · simp [Schema.frame,PortFrame,h,a,signature_iff]

inductive Individual (file : Option String) (site : Token) (vis : List String) (name : String) (cold : Bool)
    (defaults : PlaceTypes) (s : Cursor) : Header → Cursor → Prop
  | declared (input : Declared defaults s ps u) (valid : Legal (ps.schema defaults))
      (sig : PortFrame (ps.schema defaults) frame) (tail : Tail u expr t) :
      Individual file site vis name cold defaults s (assembly file site vis name cold defaults ps frame expr) t

theorem individual_iff : Reads (portHeader file site vis name cold defaults) s h t ↔
    Individual file site vis name cold defaults s h t := by
  simp only [portHeader,Schema.header,reads_bind,declared_iff,validate_iff,reads_pure,lift_iff,portFrame_iff,tail_iff,
    and_assoc,exists_and_left,exists_eq_left']
  constructor
  · rintro ⟨_,_,ps,legal,_,_,sig,_,_,expr,rfl,rfl⟩
    exact .declared ps legal sig expr
  · rintro ⟨ps,legal,sig,expr⟩
    exact ⟨_,_,ps,legal,(),_,sig,_,_,expr,rfl,rfl⟩

theorem Individual.span (h : Individual file site vis name cold defaults s x t) : Span s t := by
  cases h with | declared ps _ _ expr => exact ps.span.trans expr.span

theorem Individual.call (h : Individual file site vis name cold defaults s x t) :
    ∃ ps u f, Declared defaults s ps u ∧ Legal (ps.schema defaults) ∧
      PortFrame (ps.schema defaults) f ∧ Tail u x.expression t ∧
      ∃ q, x.declaration.procedure = some q ∧ q.name = name ∧ q.cold = cold ∧
        q.frame.logical = some (contract ps) ∧ (∀ i, i ∈ q.frame.requiredReadOnly ↔ ReadOnly ps f i) := by
  obtain ⟨input,legal,sig,tail⟩ := h
  exact ⟨_,_,_,input,legal,sig,tail,_,rfl,rfl,rfl,logical_contract _ _ _,fun _ => readOnly_iff _ _ _⟩

end ViveProofs.Parser.Headers
