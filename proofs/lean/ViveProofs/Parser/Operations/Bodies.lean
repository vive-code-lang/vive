-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Operations.Actions
import ViveProofs.Parser.Operations.Endings
import ViveProofs.Parser.Declarations.Collect

/-! The recursive operation-body reader accepts exactly a finite
tree of action sequences. Calls use nested bodies whose terminal
policy is checked, and each scope owns its own set of locals. -/
namespace ViveProofs.Parser.Operations
open Vive.Surface (Cursor)
open Vive.Surface.Operations (Action)
open Vive.Surface.Operations.Reader (actionStep sequence body)
open Declarations (Claims Series Advancing)

def Entry (child : BodyRule) (lexical : Bool) (s : Cursor) (act : Action) (t : Cursor) :=
  ActionForm child lexical s act t ∧ (lexical = true → (token t).text = "}")

abbrev Actions (child : BodyRule) (lexical : Bool) :=
  Series (fun s => (token s).text ≠ "}") (Entry child lexical)

def localNames (acts : List Action) := acts.flatMap localName

private def update (seen : Std.HashSet String) (a : Action) (used : Std.HashSet String) := Claims seen (localName a) used

private theorem publishes : Declarations.Publishes (actionStep lex child) (Entry (Reads child) lex) update := by
  intro seen s val used t
  simp [actionStep,action_iff,reads_ite,Prod.exists,Entry,update,and_assoc,exists_and_left]
  constructor
  · rintro ⟨a,used_,u,read,claims,close,rfl,rfl,rfl⟩
    exact ⟨a,rfl,read,close,claims⟩
  · rintro ⟨a,rfl,read,close,claims⟩
    exact ⟨a,_,_,read,claims,close,rfl,rfl,rfl⟩

private theorem updates : Declarations.Updates update seen acts used ↔ Claims seen (localNames acts) used := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | cons x _ ih => exact x.append ih
  · intro h
    induction acts generalizing seen with
    | nil => cases h; exact .nil
    | cons x xs ih =>
      obtain ⟨mid,first,rest⟩ := h.split
      exact .cons first (ih rest)

/-- One pair of braces and its immediate actions, parameterized by the
judgment for a child continuation. -/
inductive Layer (child : BodyRule) (lexical nested : Bool) (s : Cursor) (acts : Array Action) : Cursor → Prop
  | braced (op : (token s).text = "{") (read : Actions child lexical (advance s) acts.toList u)
      (unique_ : (localNames acts.toList).Nodup) (ending : Ending lexical nested acts) :
      Layer child lexical nested s acts (advance u)

theorem sequence_iff : Reads (sequence lex nested child) s acts t ↔ Layer (Reads child) lex nested s acts t := by
  simp [sequence,Declarations.collect_visible publishes,updates,end_iff,Prod.exists,and_assoc,exists_and_left,
    Declarations.empty_claims]
  constructor
  · rintro ⟨op,a,used,u,read,claims,ending,rfl,rfl⟩
    exact .braced op read claims.fresh.1 ending
  · rintro ⟨op,read,nd,ending⟩
    obtain ⟨seen,claims⟩ := Declarations.empty_claims.mpr nd
    exact ⟨op,_,seen,_,read,claims,ending,rfl,rfl⟩

private theorem Actions.map (h : Actions raw lex s acts t) (f : ∀ s a t, raw s a t → p s a t) :
    Actions p lex s acts t := by
  induction h with
  | stop no => exact .stop no
  | next go head _ ih => exact .next go ⟨head.1.map f,head.2⟩ ih

theorem Layer.map (h : Layer raw lex nested s acts t) (f : ∀ s a t, raw s a t → p s a t) :
    Layer p lex nested s acts t := by
  obtain ⟨op,read,nd,ending⟩ := h
  exact .braced op (Actions.map read f) nd ending

/-- The least closure under the braced layer. All children of a call
read nested bodies in the same lexical mode. -/
inductive Body (lexical : Bool) : Bool → Cursor → Array Action → Cursor → Prop
  | node (child : BodyRule) (sub : ∀ s xs t, child s xs t → Body lexical true s xs t)
      (read : Layer child lexical nested s xs t) : Body lexical nested s xs t

theorem Body.layer (h : Body lex nested s acts t) : Layer (Body lex true) lex nested s acts t := by
  obtain ⟨_,sub,read⟩ := h
  exact read.map sub

theorem Body.intro (h : Layer (Body lex true) lex nested s acts t) : Body lex nested s acts t :=
  .node _ (fun _ _ _ r => r) h

open scoped Vive.Surface.Pass.Recursion
open Lean.Order in
private theorem sound (lex : Bool) : ∀ nested, Sound (Body lex nested) (body lex nested) := by
  apply Vive.Surface.Operations.Reader.body.fixpoint_induct lex (fun f => ∀ nested, Sound (Body lex nested) (f nested))
    (admissible_pi_apply (fun nested => Sound (Body lex nested)) (fun nested => sound_admissible (Body lex nested)))
  intro f ih nested s xs t read
  exact .node _ (ih true) (sequence_iff.mp read)

theorem body_iff : Reads (body lex nested) s acts t ↔ Body lex nested s acts t := by
  refine ⟨sound lex nested s acts t,?_⟩
  intro h
  induction h with
  | node _ _ read ih =>
    rw [body,sequence_iff]
    exact read.map ih

theorem Actions.span (h : Actions child lex s acts t) (move : Advancing child) : Span s t := by
  induction h with
  | stop => exact .refl
  | next _ head _ ih => exact (head.1.span move).trans ih

theorem Body.span (h : Body lex nested s acts t) : Span s t := by
  induction h with
  | node _ _ read ih =>
    obtain ⟨_,acts,_,_⟩ := read
    exact (Span.advance.trans (Actions.span acts (fun a => ih _ _ _ a))).trans .advance

theorem Body.local_names (h : Body lex nested s acts t) : (localNames acts.toList).Nodup := by
  cases h.layer; assumption

theorem Body.ends (h : Body lex nested s acts t) : Ending lex nested acts := by
  cases h.layer; assumption

theorem Body.nested_terminal (h : Body false true s acts t) : Finished acts.toList :=
  h.ends.2 rfl (.inl rfl)

private theorem lexical_length (h : Actions child true s acts t) : acts.length ≤ 1 := by
  cases h with
  | stop => simp
  | next _ head tail =>
    cases tail with
    | stop => simp
    | next go => exact (go (head.2 rfl)).elim

theorem Body.lexical_one (h : Body true nested s acts t) : acts.size = 1 := by
  obtain ⟨_,body,_,end_⟩ := h.layer
  have bound := lexical_length body
  have nonempty := end_.1 rfl
  simp at bound
  have ne : acts.size ≠ 0 := fun e => nonempty (Array.eq_empty_of_size_eq_zero e)
  omega

end ViveProofs.Parser.Operations
