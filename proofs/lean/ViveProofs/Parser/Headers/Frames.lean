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
open Vive.Surface.Frame.Logical (bodyMarkers Header Parameter Ports Schema sourceDeclaration stateClause spawnBound stateHeader expressionTail portHeader)
open Vive.Source (Signature)
open CoreSyntax.Header (signature_iff)
open Frames (lift_iff)

def Clause (kw : String) (s : Cursor) (states : List String) (t : Cursor) :=
  if (token s).text = kw ∧ (token s 1).text ≠ "{" then States (advance s) states t else states = ["="] ∧ s = t

theorem clause_iff : Reads (stateClause kw) s xs t ↔ Clause kw s xs t := by
  by_cases bound : (token s 1).text = "{" <;> by_cases yes : (token s).text = kw <;>
    simp [Clause,stateClause,accept_bind,states_iff,bound,yes,and_assoc,exists_and_left] <;> simp [eq_comm]

theorem Clause.span (h : Clause kw s xs t) : Span s t := by
  unfold Clause at h
  split at h
  · exact Span.advance.trans h.span
  · rw [←h.2]; exact .refl

def Authority (s : Cursor) (a : Option Bool) (t : Cursor) :=
  if (token s).text = "!" then
    (token (advance s)).text = "{" ∧
    let u := advance (advance s)
    if (token u).text = "spawn" then
      (token (advance u)).text = "}" ∧ some true = a ∧ advance (advance u) = t
    else (token u).text = "}" ∧ some false = a ∧ advance u = t
  else none = a ∧ s = t

theorem authority_iff : Reads spawnBound s a t ↔ Authority s a t := by
  by_cases bang : (token s).text = "!" <;> by_cases grant : (token (advance (advance s))).text = "spawn" <;>
    simp [spawnBound,Authority,accept_bind,bang,grant,and_assoc,exists_and_left]

theorem Authority.span (h : Authority s a t) : Span s t := by
  unfold Authority at h
  split at h
  · obtain ⟨_,h⟩ := h
    dsimp at h
    split at h <;> rw [←h.2.2]
    · exact ((Span.advance.trans .advance).trans .advance).trans .advance
    · exact (Span.advance.trans .advance).trans .advance
  · rw [←h.2]; exact .refl

def schemaWords (ins success error : List String) := ["in"] ++ ins ++ ["ok"] ++ success ++ ["err"] ++ error

inductive Branded (file : Option String) (site : Token) (vis : List String) (name : String) (cold : Bool)
    (s : Cursor) : Header → Cursor → Prop
  | declared (entry : States s ins u) (close : (token u).text = ")")
      (success : Clause "->" (advance u) ok v) (failure : Clause "!" v err w)
      (auth : Authority w a z) (end_ : (token z).text = "<eof>") (sig : CoreSyntax.Header.Frame (schemaWords ins ok err) f) :
      Branded file site vis name cold s
        { declaration := sourceDeclaration file site vis name cold ({f with spawn? := a} : Signature).render {f with spawn? := a},
          outputs := [], failure := [], inputs := [], expression := #[] } (advance z)

theorem branded_iff : Reads (stateHeader file site vis name cold) s h t ↔ Branded file site vis name cold s h t := by
  simp only [stateHeader,reads_bind,states_iff,reads_expect,clause_iff,authority_iff,reads_pure,lift_iff,signature_iff,
    and_assoc,exists_and_left,exists_eq_left']
  constructor
  · rintro ⟨_,_,entry,close,_,_,_,yes,_,_,no,_,_,auth,eof,_,_,sig,rfl,rfl⟩
    exact .declared entry close yes no auth eof sig
  · rintro ⟨entry,close,yes,no,auth,eof,sig⟩
    exact ⟨_,_,entry,close,(),_,_,yes,_,_,no,_,_,auth,eof,(),_,sig,rfl,rfl⟩

theorem Branded.span (h : Branded file site vis name cold s obj t) : Span s t := by
  obtain ⟨entry,_,yes,no,auth,_⟩ := h
  exact ((((entry.span.trans .advance).trans yes.span).trans no.span).trans auth.span).trans .advance

inductive Tail (s : Cursor) : Array Token → Cursor → Prop
  | end_ (kw : (token s).text = "<eof>") : Tail s #[] (advance s)
  | expression (op : (token s).text = "=" ∨ (token s).text = "=>") : Tail s (s.tokens.extract (s.pos+1) (s.tokens.size-1)) (advance s)

theorem tail_iff : Reads expressionTail s expr t ↔ Tail s expr t := by
  by_cases op : (token s).text = "=" ∨ (token s).text = "=>"
  · simp [expressionTail,bodyMarkers,op,and_assoc,exists_and_left]
    constructor
    · rintro ⟨rfl,rfl⟩; exact .expression op
    · intro h
      cases h with
      | end_ eof => simp [eof] at op
      | expression _ => exact ⟨rfl,rfl⟩
  · simp [expressionTail,bodyMarkers,op,and_assoc,exists_and_left]
    constructor
    · rintro ⟨eof,rfl,rfl⟩; exact .end_ eof
    · intro h
      cases h with
      | end_ eof => exact ⟨eof,rfl,rfl⟩
      | expression h => contradiction

theorem Tail.span (h : Tail s expr t) : Span s t := by cases h <;> exact .advance

def assembly (file : Option String) (site : Token) (vis : List String) (name : String) (cold : Bool)
    (d : PlaceTypes) (ps : Ports) (frame : Signature) (a : Option Bool) (expr : Array Token) : Header :=
  let frame := (ps.schema d).enrich {frame with spawn? := a}
  {declaration := sourceDeclaration file site vis name cold frame.render frame,
   inputs := ps.declared.filter (·.mode != "out"), outputs := ps.outputs,
   failure := ps.failure.map Prod.fst, expression := expr}

/-- Named places use the physical slot rule, including its marker for
    inferred storage. An anonymous result always has a declared type. -/
def portField (s : Schema) (p : Parameter) (vacant : Bool) : Vive.Source.Field :=
  let mode := if !vacant && p.mode.isEmpty then Vive.Source.SlotMode.read
    else if p.mode == "val" then .value else if p.mode == "edit" then .edit else .place
  if p.name = anonymousResult then
    .slot ⟨p.name, some (s.annotation p), !vacant, mode, none⟩
  else CoreSyntax.Header.typed p.name (s.annotation p) vacant mode

theorem slot_typed : s.slot p vacant = portField s p vacant := by
  by_cases anon : p.name = anonymousResult <;>
    by_cases inferred : s.annotation p = "vacant" <;>
    simp [Schema.slot,portField,CoreSyntax.Header.typed,anon,inferred]

/-- The typed entry includes every new output as vacant. Retained inputs
    precede the ordered results of each exit when a take prevents inheritance. -/
def PortFrame (s : Schema) (frame : Signature) :=
  let formals := s.declared.map fun p => portField s p (p.mode == "out")
  let destinations := s.added.map (portField s · true)
  let exit := fun xs => if s.taken.isEmpty then Vive.Source.Exit.mk true xs
    else ⟨false, (s.inputs.filter (·.mode != "take")).map Parameter.name ++ xs⟩
  frame = {entry := formals ++ destinations, ok := exit (s.outputs.map Parameter.name), err := exit s.failure}

theorem portFrame_iff : Schema.frame s = f ↔ PortFrame s f := by
  have empty : (!s.inputs.any (·.mode == "take")) = s.taken.isEmpty := by
    unfold Schema.taken
    induction s.inputs with
    | nil => rfl
    | cons p ps ih =>
      by_cases marked : p.mode = "take" <;> simp [marked,ih]
  cases h : s.taken.isEmpty <;> simp [Schema.frame,PortFrame,empty,h,slot_typed,eq_comm]

inductive Individual (file : Option String) (site : Token) (vis : List String) (name : String) (cold : Bool)
    (defaults : PlaceTypes) (s : Cursor) : Header → Cursor → Prop
  | declared (input : Declared defaults s ps u) (valid : Legal (ps.schema defaults))
      (sig : PortFrame (ps.schema defaults) frame) (auth : Authority u a v) (tail : Tail v expr t) :
      Individual file site vis name cold defaults s (assembly file site vis name cold defaults ps frame a expr) t

theorem individual_iff : Reads (portHeader file site vis name cold defaults) s h t ↔
    Individual file site vis name cold defaults s h t := by
  simp only [portHeader,Schema.header,reads_bind,declared_iff,validate_iff,reads_pure,authority_iff,tail_iff,
    and_assoc,exists_and_left,exists_eq_left']
  constructor
  · rintro ⟨_,_,ps,legal,_,_,_,auth,_,_,expr,rfl,rfl⟩
    exact .declared ps legal (portFrame_iff.mp rfl) auth expr
  · rintro ⟨ps,legal,sig,auth,expr⟩
    cases portFrame_iff.mpr sig
    exact ⟨_,_,ps,legal,(),_,_,auth,_,_,expr,rfl,rfl⟩

theorem Individual.span (h : Individual file site vis name cold defaults s x t) : Span s t := by
  cases h with | declared ps _ _ auth expr => exact (ps.span.trans auth.span).trans expr.span

theorem Individual.call (h : Individual file site vis name cold defaults s x t) :
    ∃ ps u f a v, Declared defaults s ps u ∧ Legal (ps.schema defaults) ∧
      PortFrame (ps.schema defaults) f ∧ Authority u a v ∧ Tail v x.expression t ∧
      ∃ q, x.declaration.procedure = some q ∧ q.name = name ∧ q.cold = cold ∧
        q.frame.spawn? = a ∧ q.frame.logical = some (contract ps) ∧ (∀ i, i ∈ q.frame.requiredReadOnly ↔ ReadOnly ps f i) := by
  obtain ⟨input,legal,sig,auth,tail⟩ := h
  cases portFrame_iff.mpr sig
  exact ⟨_,_,_,_,_,input,legal,sig,auth,tail,_,rfl,rfl,rfl,rfl,logical_contract _ _ _,fun _ => readOnly_iff _ _ legal⟩

end ViveProofs.Parser.Headers
