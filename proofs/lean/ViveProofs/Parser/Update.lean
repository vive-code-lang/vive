-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Expression
import ViveProofs.Parser.Type

/-! Statement forms that begin with a name. A type annotation belongs
    to a binding. An outcome binding carries an explicit failure block.
    Indexed stores and field replacements use a single selector. -/
namespace ViveProofs.Parser.Commands
open Vive.Surface
open Vive.Surface.Parser (patternPayloads)

/-- The three recursive categories used by a statement. -/
structure Parts where
  value : ReadRule Expr
  body : BlockRule
  stmt : ReadRule Stmt

def current : Parts := ⟨Reads expression, Reads block, Reads statement⟩

structure Change (p q : Parts) (lo hi : Cursor) : Prop where
  value : Lifts p.value q.value lo hi
  body : Lifts p.body q.body lo hi
  stmt : Lifts p.stmt q.stmt lo hi

inductive Update (p : Parts) (name : Token) (s : Cursor) : Stmt → Cursor → Prop
  | store (open_ : (token s).text = "[") (index : p.value (advance s) i u) (close : (token u).text = "]")
      (eq : (token (advance u)).text = "=") (rhs : p.value (advance (advance u)) v t) (semi : (token t).text = ";") :
      Update p name s (.store name i v) (advance t)
  | field (dot : (token s).text = ".") (id : Named (advance s) (token (advance s)).text)
      (eq : (token (advance (advance s))).text = "=") (rhs : p.value (advance (advance (advance s))) v t)
      (semi : (token t).text = ";") : Update p name s (.assignField name (token (advance s)) v) (advance t)
  | outcome (payload : Payloads s bindings u) (eq : (token u).text = ":=") (rhs : p.value (advance u) x v)
      (kw : (token v).text = "else") (failure : p.body (advance v) b t) :
      Update p name s (.patternBind name bindings x b) t
  | annotated (colon : (token s).text = ":") (ty : TypeForm (advance s) annotation u)
      (eq : (token u).text = ":=") (rhs : p.value (advance u) x t) (semi : (token t).text = ";") :
      Update p name s (.bind name (some {token (advance s) with text := annotation.spelling}) x) (advance t)
  | bind (eq : (token s).text = ":=") (rhs : p.value (advance s) x t) (semi : (token t).text = ";") :
      Update p name s (.bind name none x) (advance t)
  | assign (eq : (token s).text = "=") (rhs : p.value (advance s) x t) (semi : (token t).text = ";") :
      Update p name s (.assign name x) (advance t)

def NamedUpdate (p : Parts) (s : Cursor) (v : Stmt) (t : Cursor) :=
  reserved (token s).text = false ∧ (token s).text ≠ "{" ∧ Named s (token s).text ∧
  Update p (token s) (advance s) v t

theorem Change.update (f : Change p q lo hi) (name) :
    Lifts (Update p name) (Update q name) lo hi := by
  intro s x t h
  cases h with
  | store start ix close eq val semi =>
    exact (((f.value ix).before .advance).after (Span.advance.trans .advance)).seq
      ((f.value val).after .advance) fun a b => .store start a close eq b semi
  | field dot key eq val semi =>
    exact (((f.value val).before ((Span.advance.trans .advance).trans .advance)).after .advance).map
      fun x => .field dot key eq x semi
  | outcome pattern eq val kw body =>
    exact (((f.value val).before (pattern.span.trans .advance)).after .advance).seq
      (f.body body) fun a b => .outcome pattern eq a kw b
  | annotated colon ty eq val semi =>
    exact (((f.value val).before ((Span.advance.trans ty.span.1).trans .advance)).after .advance).map
      fun x => .annotated colon ty eq x semi
  | bind eq val semi => exact (((f.value val).before .advance).after .advance).map fun x => .bind eq x semi
  | assign eq val semi => exact (((f.value val).before .advance).after .advance).map fun x => .assign eq x semi

theorem Change.named (f : Change p q (advance lo) hi) :
    Lifts (NamedUpdate p) (NamedUpdate q) lo hi := by
  rintro s x t ⟨a,b,c,d⟩
  exact (f.update _ d).lead.map fun v => ⟨a,b,c,v⟩

def heads := ["return","if","while","for","break","continue","view","scope","using","match","("]

theorem namedUpdate_iff (other : (token s).text ∉ heads) :
    Reads (statementFrom (token s)) s v t ↔ NamedUpdate current s v t := by
  rw [statementFrom.eq_def]
  split <;> try solve | exfalso; apply other; simp_all [heads]
  simp only [accept_bind, reads_bind, reads_ite, reads_identifier, reads_peek, reads_take, reads_expect,
    reads_syntaxError, reads_error, reads_pure, payloads_iff, typeRef_iff, pure_bind,
    and_assoc, exists_and_left, exists_eq_left']
  simp [NamedUpdate, and_assoc, exists_and_left]
  intro _ _ _
  constructor
  · intro h
    rcases h with ⟨_, h⟩ | ⟨bracket,_,_,ix,close,eq,_,_,val,semi,rfl,rfl⟩
    rotate_left
    · exact .store bracket ix close eq val semi
    rcases h with ⟨_, h⟩ | ⟨dot,id,_,eq,_,_,val,semi,rfl,rfl⟩
    rotate_left
    · exact .field dot id eq val semi
    rcases h with ⟨_,_,_,payload,eq,_,_,val,kw,_,body,rfl⟩ | ⟨bare,h⟩
    · exact .outcome payload eq val kw body
    rcases h with ⟨_,h⟩ | ⟨colon,_,_,ty,eq,_,_,val,semi,rfl,rfl⟩
    rotate_left
    · exact .annotated colon ty eq val semi
    rcases h with ⟨_,eq,_,_,val,semi,rfl,rfl⟩ | ⟨eq,_,_,val,h⟩
    · exact .assign eq val semi
    rcases h with ⟨_,semi,rfl,rfl⟩ | ⟨kw,_,body,rfl⟩
    · exact .bind eq val semi
    · exact .outcome (.absent bare) eq val kw body
  · intro h
    cases h with
    | store bracket ix close eq val semi =>
      exact .inr ⟨bracket,_,_,ix,close,eq,_,_,val,semi,rfl,rfl⟩
    | field dot id eq val semi =>
      exact .inl ⟨by simp [dot],.inr ⟨dot,id,by simp [eq],eq,_,_,val,semi,rfl,rfl⟩⟩
    | annotated colon ty eq val semi =>
      simp only [colon, String.reduceEq, not_true_eq_false, not_false_eq_true, true_and, false_and, or_false, false_or]
      exact ⟨_,_,ty,eq,_,_,val,semi,rfl,rfl⟩
    | assign eq val semi =>
      simp only [eq, String.reduceEq, not_true_eq_false, not_false_eq_true, true_and, false_and, or_false, false_or]
      exact ⟨_,_,val,semi,rfl,rfl⟩
    | bind eq val semi =>
      simp only [eq, String.reduceEq, not_true_eq_false, not_false_eq_true, true_and, false_and, or_false, false_or]
      exact ⟨_,_,val,.inl ⟨by simp [semi],semi,rfl,rfl⟩⟩
    | outcome payload eq val kw body =>
      cases payload with
      | absent bare =>
        simp only [eq, String.reduceEq, not_true_eq_false, not_false_eq_true, true_and, false_and, or_false, false_or]
        exact ⟨_,_,val,.inr ⟨kw,_,body,rfl⟩⟩
      | names left nonempty first rest right =>
        simp only [left, String.reduceEq, not_true_eq_false, not_false_eq_true, true_and, false_and, or_false, false_or]
        exact ⟨_,_,.names left nonempty first rest right,eq,_,_,val,kw,_,body,rfl⟩

end ViveProofs.Parser.Commands
