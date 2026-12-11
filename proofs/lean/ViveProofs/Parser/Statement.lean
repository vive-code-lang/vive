-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Control

/-! The body grammar shared by the ordinary and logical profiles.
    A block consists of braced statements. A statement contains
    expressions, nested blocks and statements. Closing the statement
    relation also closes the spawned block parameter of each profile. -/

namespace ViveProofs.Parser
open Vive.Surface
open Commands

abbrev StatementRule := ReadRule Stmt

/-- One level of the statement grammar given a grammar for children. -/
def partsAt (mode : Bool) (child : StatementRule) : Parts := ⟨Phrase mode (Braces child) 1, Braces child, child⟩

inductive StatementAt (mode : Bool) : Cursor → Stmt → Cursor → Prop
  | node (child : StatementRule) (sub : ∀ s x t, child s x t → StatementAt mode s x t)
      (form : Stated (partsAt mode child) s x t) : StatementAt mode s x t

def BlockAt (mode : Bool) : BlockRule := Braces (StatementAt mode)
def ValueAt (mode : Bool) : ExprRule := Phrase mode (BlockAt mode)

abbrev parts := partsAt false
abbrev Statement := StatementAt false
abbrev Block := BlockAt false
abbrev Value := ValueAt false

abbrev Logical.Statement := StatementAt true
abbrev Logical.Block := BlockAt true
abbrev Logical.Value := ValueAt true

theorem StatementAt.intro (h : Stated (partsAt mode (StatementAt mode)) s x t) : StatementAt mode s x t :=
  .node _ (fun _ _ _ v => v) h

theorem Lifts.partsAt {p q : StatementRule} (f : Lifts p q lo hi) (mode : Bool) :
    Change (Parser.partsAt mode p) (Parser.partsAt mode q) lo hi := by
  have body : Lifts (Braces p) (Braces q) lo hi := Lifts.braces f.later
  exact ⟨body.phrase mode 1, body, f⟩

theorem Lifts.parts {p q : StatementRule} (f : Lifts p q lo hi) : Change (parts p) (parts q) lo hi :=
  f.partsAt false

theorem StatementAt.framed : Framed (StatementAt mode) := by
  intro s x t h
  induction h with
  | @node s x t child sub form ih =>
    have f : Lifts child child (advance s) t := fun v => .known (ih _ _ _ v) v
    exact ((f.partsAt mode).stated form).span

theorem StatementAt.form (tree : StatementAt mode s x t) : Stated (partsAt mode (StatementAt mode)) s x t := by
  cases tree with
  | node child sub layer =>
    have f : Lifts child (StatementAt mode) (advance s) t := fun v =>
      .known (StatementAt.framed (sub _ _ _ v)) (sub _ _ _ v)
    exact ((f.partsAt mode).stated layer).get

namespace Statement
export StatementAt (intro form framed)
end Statement

theorem readStmt_framed : Framed (Reads statement) := fun h => forward.statement _ _ _ h

theorem readBlock_eq : Reads block = Braces (Reads statement) := by
  funext s x t
  rw [block, braces_iff]

private theorem readLayer (h : Profile mode s) :
    Reads statement s x t ↔ Stated (partsAt mode (Reads statement)) s x t := by
  have eq : partsAt mode (Reads statement) = ⟨Phrase mode (Reads block) 1, Reads block, Reads statement⟩ := by
    rw [readBlock_eq]; rfl
  rw [stated_iff, eq]
  let target : Parts := ⟨Phrase mode (Reads block) 1, Reads block, Reads statement⟩
  have vals (u v : Cursor) (y) (before : Span (advance s) u) : current.value u y v ↔ target.value u y v :=
    phrase_iff (h.next (Span.advance.trans before)) (by decide) (by decide)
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
      ⟨Phrase.framed readBlock_framed 1 v, fun a _ => (vals _ _ _ a).mpr v⟩
    have change_ : Change target current (advance s) t := ⟨values,bodies,cmds⟩
    exact (change_.stated form).get

/-- Independent statement grammar and the production reader
    agree on the result, collected statement heads and final cursor. -/
theorem statementAt_iff (h : Profile mode s) : Reads statement s x t ↔ StatementAt mode s x t := by
  have ih (u v : Cursor) (y) (before : Span (advance s) u) (middle : Span u v) (after : Span v t) :
      Reads statement u y v ↔ StatementAt mode u y v :=
    statementAt_iff (h.next (Span.advance.trans before))
  rw [readLayer h]
  constructor
  · intro form
    have f : Lifts (Reads statement) (StatementAt mode) (advance s) t := fun v =>
      ⟨readStmt_framed v, fun a b => (ih _ _ _ a (readStmt_framed v) b).mp v⟩
    exact .intro ((f.partsAt mode).stated form).get
  · intro tree
    have f : Lifts (StatementAt mode) (Reads statement) (advance s) t := fun v =>
      ⟨StatementAt.framed v, fun a b => (ih _ _ _ a (StatementAt.framed v) b).mpr v⟩
    exact ((f.partsAt mode).stated tree.form).get
termination_by t.pos - s.pos
decreasing_by
  have a := before.forward
  have b := middle.forward
  have c := after.forward
  simp only [advance] at a
  omega

theorem Profile.blocks {mode : Bool} (h : Profile mode s) (t : Cursor) :
    Lifts (Reads block) (BlockAt mode) s t ∧ Lifts (BlockAt mode) (Reads block) s t := by
  rw [readBlock_eq, BlockAt]
  constructor
  · apply Lifts.braces
    intro u y v read
    exact ⟨readStmt_framed read, fun a _ => (statementAt_iff (h.next (Span.advance.trans a))).mp read⟩
  · apply Lifts.braces
    intro u y v tree
    exact ⟨StatementAt.framed tree, fun a _ => (statementAt_iff (h.next (Span.advance.trans a))).mpr tree⟩

theorem blockAt_iff (h : Profile mode s) : Reads block s xs t ↔ BlockAt mode s xs t :=
  ⟨fun r => ((h.blocks t).1 r).get,fun d => ((h.blocks t).2 d).get⟩

/-- All value forms, including spawned tasks, use the closed grammar. -/
theorem valueAt_iff (h : Profile mode s) (low : 0 < m) (high : m ≤ 12) :
    ReadExpr m s x t ↔ ValueAt mode m s x t := by
  rw [phrase_iff h low high]
  obtain ⟨f,g⟩ := h.blocks t
  exact ⟨fun r => (f.phrase mode m r).get, fun d => (g.phrase mode m d).get⟩

theorem statement_iff (h : Ordinary s) : Reads statement s x t ↔ Statement s x t := statementAt_iff h
theorem block_iff (h : Ordinary s) : Reads block s xs t ↔ Block s xs t := blockAt_iff h
theorem value_iff (h : Ordinary s) (low : 0 < m) (high : m ≤ 12) :
    ReadExpr m s x t ↔ Value m s x t := valueAt_iff h low high

/-- The mixed-profile scanner supplies every operator level used by
    the logical expression reader and its nested blocks. -/
theorem Logical.lexed_value_iff (input : lexMixed path text line = .ok s.tokens) (mode : s.logicalFrame = true)
    (low : 0 < m) (high : m ≤ 12) : Pass.finish (expression m) s = .ok (x,t) ↔ Logical.Value m s x t := by
  rw [finish_iff]
  exact valueAt_iff ⟨mode,lexMixed_ranked input,lexMixed_decimals input⟩ low high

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
