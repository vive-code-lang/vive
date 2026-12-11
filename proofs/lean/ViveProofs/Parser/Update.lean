-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Expression
import ViveProofs.Parser.Type

/-! Statement forms that begin with a name. A type annotation belongs
    to a binding. An outcome binding carries an explicit failure block.
    Indexed stores and field replacements use a single selector. -/
namespace ViveProofs.Parser.Commands
open Vive.Surface
open Vive.Surface.Parser (assignmentOp patternPayloads)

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

def Parts.branch (p : Parts) (s : Cursor) (xs : Array Stmt) (t : Cursor) :=
  ((token s).text = "{" ∧ p.body s xs t) ∨
  ((token s).text = "return" ∧ ∃ cmd, p.stmt s cmd t ∧ xs = #[cmd])

theorem Change.branch (f : Change p q lo hi) : Lifts p.branch q.branch lo hi := by
  rintro s x t (⟨kw,body⟩ | ⟨kw,cmd,read,eq⟩)
  · exact (f.body body).map fun h => .inl ⟨kw,h⟩
  · exact (f.stmt read).map fun h => .inr ⟨kw,cmd,h,eq⟩

theorem reads_branch : Reads branchBody s xs t ↔ current.branch s xs t := by
  rw [branchBody.eq_def]
  simp only [reads_bind,reads_peek,and_assoc,exists_and_left,exists_eq_left']
  split <;> simp_all [Parts.branch,current,reads_bind,reads_pure,reads_syntaxError] <;> simp [eq_comm]

inductive AssignmentOp : Cursor → Option Token → Cursor → Prop where
  | plain (eq : (token s).text = "=") : AssignmentOp s none (advance s)
  | compound (numeric : 5 ≤ priority (token s).text) (eq : (token (advance s)).text = "=") :
      AssignmentOp s (some (token s)) (advance (advance s))

theorem AssignmentOp.span (op : AssignmentOp s k t) : Span s t := by
  cases op <;> first | exact .advance | exact Span.advance.trans .advance

private theorem AssignmentOp.excludes (op : AssignmentOp s k t) : (token s).text ∉ ["[",".","(",":",":="] := by
  cases op with
  | plain eq => simp [eq]
  | compound numeric _ =>
    intro h
    have all : ∀ w ∈ ["[",".","(",":",":="], priority w = 0 := by decide +kernel
    have low := all _ h
    omega

theorem reads_assignment : Reads (assignmentOp dotted) s op t ↔ AssignmentOp s op t := by
  unfold assignmentOp
  simp only [accept_bind, reads_bind, reads_ite, reads_peek, reads_take, reads_expect,
    reads_syntaxError, reads_error, reads_pure, pure_bind, and_assoc, exists_and_left, exists_eq_left']
  simp [and_assoc,exists_and_left,numeric_iff]
  constructor
  · rintro (⟨_,numeric,eq,rfl,rfl⟩ | ⟨eq,rfl,rfl⟩)
    · exact .compound numeric eq
    · exact .plain eq
  · intro h
    cases h with
    | plain eq => exact .inr ⟨eq,rfl,rfl⟩
    | compound numeric eq =>
      have ne : (token s).text ≠ "=" := by
        intro same
        rw [same] at numeric
        exact (by decide +kernel : ¬5 ≤ priority "=") numeric
      exact .inl ⟨ne,numeric,eq,rfl,rfl⟩

inductive Update (p : Parts) (name : Token) (s : Cursor) : Stmt → Cursor → Prop
  | store (open_ : (token s).text = "[") (index : p.value (advance s) i u) (close : (token u).text = "]")
      (eq : (token (advance u)).text = "=") (rhs : p.value (advance (advance u)) v t) (semi : (token t).text = ";") :
      Update p name s (.store name i v) (advance t)
  | field (dot : (token s).text = ".") (id : Named (advance s) (token (advance s)).text)
      (op : AssignmentOp (advance (advance s)) key u) (rhs : p.value u v t) (semi : (token t).text = ";") :
      Update p name s (.assignField name (token (advance s))
        (key.elim v fun t => .binary t (.field (.name name) (token (advance s))) v)) (advance t)
  | outcome (payload : Payloads s bindings u) (eq : (token u).text = ":=") (rhs : p.value (advance u) x v)
      (kw : (token v).text = "else") (failure : p.branch (advance v) b t) :
      Update p name s (.patternBind name bindings x b) t
  | annotated (colon : (token s).text = ":") (ty : TypeForm (advance s) annotation u)
      (eq : (token u).text = ":=") (rhs : p.value (advance u) x t) (semi : (token t).text = ";") :
      Update p name s (.bind name (some {token (advance s) with text := annotation.spelling}) x) (advance t)
  | bind (eq : (token s).text = ":=") (rhs : p.value (advance s) x t) (semi : (token t).text = ";") :
      Update p name s (.bind name none x) (advance t)
  | assign (op : AssignmentOp s key u) (rhs : p.value u x t) (semi : (token t).text = ";") :
      Update p name s (.assign name (key.elim x fun t => .binary t (.name name) x)) (advance t)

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
    exact (((f.value val).before ((Span.advance.trans .advance).trans eq.span)).after .advance).map
      fun x => .field dot key eq x semi
  | outcome pattern eq val kw body =>
    exact (((f.value val).before (pattern.span.trans .advance)).after .advance).seq
      (f.branch body) fun a b => .outcome pattern eq a kw b
  | annotated colon ty eq val semi =>
    exact (((f.value val).before ((Span.advance.trans ty.span.1).trans .advance)).after .advance).map
      fun x => .annotated colon ty eq x semi
  | bind eq val semi => exact (((f.value val).before .advance).after .advance).map fun x => .bind eq x semi
  | assign eq val semi => exact (((f.value val).before eq.span).after .advance).map fun x => .assign eq x semi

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
    reads_syntaxError, reads_error, reads_pure, reads_assignment, reads_branch, payloads_iff, typeRef_iff, pure_bind,
    and_assoc, exists_and_left, exists_eq_left']
  simp [NamedUpdate, and_assoc, exists_and_left]
  intro _ _ _
  constructor
  · intro h
    rcases h with ⟨_, h⟩ | ⟨bracket,_,_,ix,close,eq,_,_,val,semi,rfl,rfl⟩
    rotate_left
    · exact .store bracket ix close eq val semi
    rcases h with ⟨_, h⟩ | ⟨dot,id,_,_,_,eq,_,_,val,semi,rfl,rfl⟩
    rotate_left
    · exact .field dot id eq val semi
    rcases h with ⟨_,_,_,payload,eq,_,_,val,kw,_,body,rfl⟩ | ⟨bare,h⟩
    · exact .outcome payload eq val kw body
    rcases h with ⟨_,h⟩ | ⟨colon,_,_,ty,eq,_,_,val,semi,rfl,rfl⟩
    rotate_left
    · exact .annotated colon ty eq val semi
    rcases h with ⟨_,_,_,eq,_,_,val,semi,rfl,rfl⟩ | ⟨eq,_,_,val,h⟩
    · exact .assign eq val semi
    rcases h with ⟨_,semi,rfl,rfl⟩ | ⟨kw,_,body,rfl⟩
    · exact .bind eq val semi
    · exact .outcome (.absent bare) eq val kw body
  · intro h
    cases h with
    | store bracket ix close eq val semi =>
      exact .inr ⟨bracket,_,_,ix,close,eq,_,_,val,semi,rfl,rfl⟩
    | field dot id eq val semi =>
      have clear := eq.excludes
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at clear
      exact .inl ⟨by simp [dot],.inr ⟨dot,id,clear.2.1,_,_,eq,_,_,val,semi,rfl,rfl⟩⟩
    | annotated colon ty eq val semi =>
      simp only [colon, String.reduceEq, not_true_eq_false, not_false_eq_true, true_and, false_and, or_false, false_or]
      exact ⟨_,_,ty,eq,_,_,val,semi,rfl,rfl⟩
    | assign eq val semi =>
      have clear := eq.excludes
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at clear
      obtain ⟨a,b,c,d,e⟩ := clear
      simp only [a,b,c,d,e,not_false_eq_true,true_and,false_and,or_false,false_or]
      exact ⟨_,_,eq,_,_,val,semi,rfl,rfl⟩
    | bind eq val semi =>
      simp only [eq, String.reduceEq, not_true_eq_false, not_false_eq_true, true_and, false_and, or_false, false_or]
      exact ⟨_,_,val,.inl ⟨by simp [semi],semi,rfl,rfl⟩⟩
    | outcome payload eq val kw body =>
      cases payload with
      | absent bare =>
        simp only [eq, String.reduceEq, not_true_eq_false, not_false_eq_true, true_and, false_and, or_false, false_or]
        exact ⟨_,_,val,.inr ⟨kw,_,body,rfl⟩⟩
      | names left nonempty bindings right =>
        simp only [left, String.reduceEq, not_true_eq_false, not_false_eq_true, true_and, false_and, or_false, false_or]
        exact ⟨_,_,.names left nonempty bindings right,eq,_,_,val,kw,_,body,rfl⟩

end ViveProofs.Parser.Commands
