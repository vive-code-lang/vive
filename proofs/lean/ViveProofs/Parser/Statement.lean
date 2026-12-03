-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Control

/-! The ordinary body grammar. A block consists of braced statements.
    A statement contains expressions, nested blocks and statements.
    Closing the relation for statements also closes the spawned block
    parameter throughout the expression grammar. -/

namespace ViveProofs.Parser
open Vive.Surface
open Commands

abbrev StatementRule := ReadRule Stmt

/-- One level of the statement grammar given a grammar for children. -/
def parts (child : StatementRule) : Parts := ⟨Expression (Braces child) 1, Braces child, child⟩

inductive Statement : Cursor → Stmt → Cursor → Prop
  | node (child : StatementRule) (sub : ∀ s x t, child s x t → Statement s x t)
      (form : Stated (parts child) s x t) : Statement s x t

def Block : BlockRule := Braces Statement
def Value : ExprRule := Expression Block

theorem Statement.intro (h : Stated (parts Statement) s x t) : Statement s x t :=
  .node Statement (fun _ _ _ v => v) h

theorem Lifts.parts {p q : StatementRule} (f : Lifts p q lo hi) : Change (parts p) (parts q) lo hi := by
  have body : Lifts (Braces p) (Braces q) lo hi := Lifts.braces f.later
  exact ⟨body.expression 1, body, f⟩

theorem Statement.framed : Framed Statement := by
  intro s x t h
  induction h with
  | @node s x t child sub form ih =>
    have f : Lifts child child (advance s) t := fun v => .known (ih _ _ _ v) v
    exact (f.parts.stated form).span

theorem Statement.form (tree : Statement s x t) : Stated (parts Statement) s x t := by
  cases tree with
  | node child sub layer =>
    have f : Lifts child Statement (advance s) t := fun v =>
      .known (Statement.framed (sub _ _ _ v)) (sub _ _ _ v)
    exact (f.parts.stated layer).get

theorem readStmt_framed : Framed (Reads statement) := fun h => forward.statement _ _ _ h

theorem readBlock_eq : Reads block = Braces (Reads statement) := by
  funext s x t
  rw [block, braces_iff]

private theorem readLayer (h : Ordinary s) :
    Reads statement s x t ↔ Stated (parts (Reads statement)) s x t := by
  have eq : parts (Reads statement) = ⟨Expression (Reads block) 1, Reads block, Reads statement⟩ := by
    rw [readBlock_eq]; rfl
  rw [stated_iff, eq]
  let target : Parts := ⟨Expression (Reads block) 1, Reads block, Reads statement⟩
  have vals (u v : Cursor) (y) (before : Span (advance s) u) : current.value u y v ↔ target.value u y v :=
    expression_iff (h.next (Span.advance.trans before)) (by decide) (by decide)
  have bodies : Lifts (Reads block) (Reads block) (advance s) t := Lifts.id (p := Reads block) readBlock_framed
  have cmds : Lifts (Reads statement) (Reads statement) (advance s) t := Lifts.id (p := Reads statement) readStmt_framed
  constructor
  · intro form
    have values : Lifts current.value target.value (advance s) t := fun v =>
      ⟨readExpr_framed _ v, fun a _ => (vals _ _ _ a).mp v⟩
    have change_ : Change current target (advance s) t := ⟨values,bodies,cmds⟩
    exact (change_.stated form).get
  · intro form
    have values : Lifts target.value current.value (advance s) t := fun v =>
      ⟨Expression.framed readBlock_framed 1 v, fun a _ => (vals _ _ _ a).mpr v⟩
    have change_ : Change target current (advance s) t := ⟨values,bodies,cmds⟩
    exact (change_.stated form).get

/-- Independent ordinary statement grammar and the production reader
    agree on the result, collected statement heads and final cursor. -/
theorem statement_iff (h : Ordinary s) : Reads statement s x t ↔ Statement s x t := by
  have ih (u v : Cursor) (y) (before : Span (advance s) u) (middle : Span u v) (after : Span v t) :
      Reads statement u y v ↔ Statement u y v :=
    statement_iff (h.next (Span.advance.trans before))
  rw [readLayer h]
  constructor
  · intro form
    have f : Lifts (Reads statement) Statement (advance s) t := fun v =>
      ⟨readStmt_framed v, fun a b => (ih _ _ _ a (readStmt_framed v) b).mp v⟩
    exact .intro (f.parts.stated form).get
  · intro tree
    have f : Lifts Statement (Reads statement) (advance s) t := fun v =>
      ⟨Statement.framed v, fun a b => (ih _ _ _ a (Statement.framed v) b).mpr v⟩
    exact (f.parts.stated tree.form).get
termination_by t.pos - s.pos
decreasing_by
  have a := before.forward
  have b := middle.forward
  have c := after.forward
  simp only [advance] at a
  omega

private theorem closed (h : Ordinary s) (t : Cursor) :
    Lifts (Reads block) Block s t ∧ Lifts Block (Reads block) s t := by
  rw [readBlock_eq, Block]
  constructor
  · apply Lifts.braces
    intro u y v read
    exact ⟨readStmt_framed read, fun a _ => (statement_iff (h.next (Span.advance.trans a))).mp read⟩
  · apply Lifts.braces
    intro u y v tree
    exact ⟨Statement.framed tree, fun a _ => (statement_iff (h.next (Span.advance.trans a))).mpr tree⟩

theorem block_iff (h : Ordinary s) : Reads block s xs t ↔ Block s xs t :=
  ⟨fun r => ((closed h t).1 r).get,fun d => ((closed h t).2 d).get⟩

/-- All value forms, including spawned tasks, use the closed grammar. -/
theorem value_iff (h : Ordinary s) (low : 0 < m) (high : m ≤ 12) :
    ReadExpr m s x t ↔ Value m s x t := by
  rw [expression_iff h low high]
  obtain ⟨f,g⟩ := closed h t
  exact ⟨fun r => (f.expression m r).get, fun d => (g.expression m d).get⟩

/-- Context at the start of a standalone body, including its optional
    collection of direct calls. -/
def beginBody (path : String) (ts : Array Token) (collect : Bool) : Cursor :=
  {path, tokens := ts, collectedCalls := if collect then some [] else none}

private theorem body_ended (h : Ordinary s) :
    Pass.finish (do let b ← block; expect "<eof>"; return b) s = .ok (body,end_) ↔
      ∃ u, Block s body u ∧ (token u).text = "<eof>" ∧ advance u = end_ := by
  rw [finish_iff]
  simp [reads_bind,block_iff h,and_assoc,exists_and_left]
  constructor
  · rintro ⟨_,u,node,last,eq,rfl⟩; exact ⟨u,node,last,eq⟩
  · rintro ⟨u,node,last,eq⟩; exact ⟨_,u,node,last,eq,rfl⟩

/-- Exact relationship with the standalone source entry point. The
    end marker immediately follows the closing brace. -/
theorem parseBody_iff : parseBody path text line collect = .ok (body,calls) ↔
    ∃ ts u, lex path text line = .ok ts ∧ Block (beginBody path ts collect) body u ∧
      (token u).text = "<eof>" ∧ u.collectedCalls.getD [] = calls := by
  let run : Parse (Array Stmt) := do let b ← block; expect "<eof>"; return b
  unfold parseBody
  cases input : lex path text line with
  | error e => simp [input,bind,Except.bind]
  | ok ts =>
    let s := beginBody path ts collect
    have h : Ordinary s := Ordinary.ofLex input rfl
    have ending (b t) := body_ended (body := b) (end_ := t) h
    change ∀ b t, Pass.finish run s = .ok (b,t) ↔ _ at ending
    simp only [input, Except.ok.injEq, and_assoc, exists_and_left, exists_eq_left']
    change ((Pass.finish run s) >>= fun (b,t) => pure (b,t.collectedCalls.getD [])) = _ ↔ _
    constructor
    · intro read
      cases hit : Pass.finish run s with
      | error e => simp [hit,bind,Except.bind] at read
      | ok v =>
        obtain ⟨b,t⟩ := v
        simp [hit,bind,Except.bind] at read
        obtain ⟨rfl,rfl⟩ := read
        obtain ⟨u,node,last,rfl⟩ := (ending _ _).mp hit
        exact ⟨u,node,last,rfl⟩
    · rintro ⟨u,node,last,rfl⟩
      rw [(ending _ _).mpr ⟨u,node,last,rfl⟩]
      rfl

end ViveProofs.Parser
