-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Unpack
import ViveProofs.Parser.Return

/-! Control flow and statement dispatch. The statement grammar fixes the
    site of each emitted node and the optional statement-head map. -/
namespace ViveProofs.Parser.Commands
open Vive.Surface

inductive Alternative (p : Parts) (s : Cursor) : Array Stmt → Cursor → Prop
  | none (end_ : (token s).text ≠ "else") : Alternative p s #[] s
  | next (kw : (token s).text = "else") (cond : (token (advance s)).text = "if")
      (read : p.stmt (advance s) x t) : Alternative p s #[x] t
  | branch (kw : (token s).text = "else") (cond : (token (advance s)).text ≠ "if")
      (read : p.branch (advance s) xs t) : Alternative p s xs t

def Conditional (p : Parts) (s : Cursor) (cmd : Stmt) (t : Cursor) :=
  ∃ cond u, p.value (advance s) cond u ∧ ∃ yes v, p.branch u yes v ∧
    ∃ no, Alternative p v no t ∧ cmd = .branch cond yes no

def While (p : Parts) (s : Cursor) (cmd : Stmt) (t : Cursor) :=
  ∃ cond u, p.value (advance s) cond u ∧ ∃ body, p.body u body t ∧ cmd = .loop cond body

def afterZero (s : Cursor) := if (token s).text = "0" then advance s else s

theorem afterZero_span (s : Cursor) : Span s (afterZero s) := by
  unfold afterZero
  split
  · exact .advance
  · exact .refl

def Count (p : Parts) (s : Cursor) (cmd : Stmt) (t : Cursor) :=
  let name := advance s
  let in_ := advance name
  let dots := afterZero (advance in_)
  Named name (token name).text ∧ (token in_).text = "in" ∧
    (token dots).text = ".." ∧ ∃ e u, p.value (advance dots) e u ∧
      ∃ b, p.body u b t ∧ cmd = .count (token name) e b

def Capture (p : Parts) (s : Cursor) (cmd : Stmt) (t : Cursor) :=
  let name := advance s
  let bind := advance name
  Named name (token name).text ∧ (token bind).text = ":=" ∧ ∃ e u, p.value (advance bind) e u ∧
    (token u).text = ";" ∧ cmd = .capture (token name) e ∧ t = advance u

def TaskScope (p : Parts) (s : Cursor) (cmd : Stmt) (t : Cursor) :=
  Named (advance s) (token (advance s)).text ∧ ∃ b, p.body (advance (advance s)) b t ∧
    cmd = .taskScope (token (advance s)) b

def Acquiring (p : Parts) (s : Cursor) (cmd : Stmt) (t : Cursor) :=
  let policy := advance s
  let name := advance policy
  let bind := advance name
  ((token policy).text = "keep" ∨ (token policy).text = "replace") ∧ Named name (token name).text ∧
    (token bind).text = ":=" ∧ ∃ e u, p.value (advance bind) e u ∧ (token u).text = ";" ∧ (e matches .call ..) ∧
      cmd = .usingOwner (token policy) (token name) e ∧ t = advance u

def Command (p : Parts) (s : Cursor) (cmd : Stmt) (t : Cursor) :=
  match (token s).text with
  | "return" => Return p s cmd t
  | "if" => Conditional p s cmd t
  | "while" => While p s cmd t
  | "for" => Count p s cmd t
  | "break" | "continue" =>
    (token (advance s)).text = ";" ∧ cmd = Stmt.transfer (token s) ∧ t = advance (advance s)
  | "view" => Capture p s cmd t
  | "scope" => TaskScope p s cmd t
  | "using" => Acquiring p s cmd t
  | "match" => Matched p (BranchBody p) s cmd t
  | "(" => Unpack p s cmd t
  | _ => NamedUpdate p s cmd t

def Stated (p : Parts) (s : Cursor) (cmd : Stmt) (t : Cursor) :=
  ∃ u, Command p s cmd u ∧ t = remember cmd.site (token s) u

theorem Change.alternative (f : Change p q lo hi) : Lifts (Alternative p) (Alternative q) lo hi := by
  intro s xs t h
  cases h with
  | none stop => exact .known .refl (.none stop)
  | next kw cond h => exact ((f.stmt h).before .advance).map (.next kw cond)
  | branch kw cond h => exact ((f.branch h).before .advance).map (.branch kw cond)

theorem Change.conditional (f : Change p q (advance lo) hi) :
    Lifts (Conditional p) (Conditional q) lo hi := by
  rintro s x t ⟨cond,u,val,yes,v,first,no,second,eq⟩
  exact ((f.value val).seq ((f.branch first).seq (f.alternative second) And.intro)
    fun a ⟨b,c⟩ => ⟨cond,u,a,yes,v,b,no,c,eq⟩).lead

theorem Change.command (f : Change p q (advance lo) hi) : Lifts (Command p) (Command q) lo hi := by
  intro s x t h
  unfold Command at h ⊢
  split at h
  · exact f.returns h
  · exact f.conditional h
  · obtain ⟨cond,u,val,body,block,eq⟩ := h
    exact ((f.value val).seq (f.body block) fun a b => ⟨cond,u,a,body,b,eq⟩).lead
  · obtain ⟨name,kw,dots,e,u,val,b,block,eq⟩ := h
    have before : Span (advance s) (advance (afterZero (advance (advance (advance s))))) :=
      ((Span.advance.trans .advance).trans (afterZero_span _)).trans .advance
    exact (((f.value val).before before).seq (f.body block) fun a blk => ⟨name,kw,dots,e,u,a,b,blk,eq⟩).lead
  all_goals try solve
    | obtain ⟨semi,eq,rfl⟩ := h
      exact .known (Span.advance.trans .advance) ⟨semi,eq,rfl⟩
  · obtain ⟨name,eq,e,u,val,semi,x,rfl⟩ := h
    exact (((f.value val).before (Span.advance.trans .advance)).after .advance).lead.map
      fun a => ⟨name,eq,e,u,a,semi,x,rfl⟩
  · obtain ⟨name,b,body,eq⟩ := h
    exact ((f.body body).before .advance).lead.map fun v => ⟨name,b,v,eq⟩
  · obtain ⟨policy,name,eq,e,u,val,semi,call,cmd,rfl⟩ := h
    exact (((f.value val).before ((Span.advance.trans .advance).trans .advance)).after .advance).lead.map
      fun a => ⟨policy,name,eq,e,u,a,semi,call,cmd,rfl⟩
  · exact f.matched f.branchBody h
  · exact f.unpack h
  · exact f.named h

theorem Change.stated (f : Change p q (advance lo) hi) : Lifts (Stated p) (Stated q) lo hi := by
  rintro s cmd t ⟨u,h,rfl⟩
  exact ((f.command h).after (remembered _ _ _)).map fun c => ⟨u,c,rfl⟩

private theorem readAlt : Alternative current s ys t ↔
    ((token s).text ≠ "else" ∧ ys = #[] ∧ t = s) ∨
    ((token s).text = "else" ∧
      (((token (advance s)).text = "if" ∧ ∃ stmt, Reads statement (advance s) stmt t ∧ ys = #[stmt]) ∨
       ((token (advance s)).text ≠ "if" ∧ current.branch (advance s) ys t))) := by
  constructor
  · intro h
    cases h with
    | none stop => exact .inl ⟨stop,rfl,rfl⟩
    | next kw cond h => exact .inr ⟨kw,.inl ⟨cond,_,h,rfl⟩⟩
    | branch kw cond h => exact .inr ⟨kw,.inr ⟨cond,h⟩⟩
  · rintro (⟨stop,rfl,rfl⟩ | ⟨kw,⟨cond,_,h,rfl⟩ | ⟨cond,h⟩⟩)
    · exact .none stop
    · exact .next kw cond h
    · exact .branch kw cond h

private theorem fail_read : ¬ Reads (liftM (failAt path site code msg : Except String α)) (s : Cursor) x t := by
  intro h; cases h

theorem command_iff : Reads (statementFrom (token s)) s x t ↔ Command current s x t := by
  unfold Command
  split
  · exact return_iff (by assumption)
  all_goals try solve | exact unpack_iff (by assumption)
  all_goals try solve | exact matched_iff (by assumption)
  all_goals try solve | apply namedUpdate_iff; simp_all [heads]
  all_goals rename_i kw; rw [statementFrom.eq_def,kw]
  all_goals simp only [reads_bind,reads_discard,reads_take,reads_peek,reads_get,reads_ite,
    reads_identifier,reads_expect,reads_pure,reads_error,reads_branch,fail_read,accept_bind,
    and_assoc,exists_and_left,exists_eq_left']
  all_goals try simp only [Conditional,readAlt]
  all_goals simp [Conditional,While,Count,TaskScope,Acquiring,Capture,readAlt,current,and_assoc,exists_and_left]
  all_goals simp only [eq_comm (a := x), eq_comm (a := t), implies_true]
  case h_2 =>
    repeat' first | apply exists_congr; intro _ | apply and_congr_right; intro _
    constructor
    · rintro (⟨end_,same,stop⟩ | ⟨kw,⟨yes,_,body,same⟩ | ⟨no,_,body,same⟩⟩)
      · exact ⟨_,.inl ⟨end_,rfl,stop⟩,same⟩
      · exact ⟨_,.inr ⟨kw,.inl ⟨yes,_,body,rfl⟩⟩,same⟩
      · exact ⟨_,.inr ⟨kw,.inr ⟨no,body⟩⟩,same⟩
    · rintro ⟨_,⟨end_,rfl,stop⟩ | ⟨kw,⟨yes,_,body,rfl⟩ | ⟨no,body⟩⟩,same⟩
      · exact .inl ⟨end_,same,stop⟩
      · exact .inr ⟨kw,.inl ⟨yes,_,body,same⟩⟩
      · exact .inr ⟨kw,.inr ⟨no,_,body,same⟩⟩
  case h_4 =>
    by_cases zero : (token (advance (advance (advance s)))).text = "0" <;> simp [afterZero,zero]
  case h_9 =>
    intro _ _ _
    apply exists_congr
    intro e
    cases e <;> simp

theorem stated_iff : Reads statement s cmd t ↔ Stated current s cmd t := by
  rw [statement]
  change Reads (do
    let tok ← peek
    let stmt ← statementFrom tok
    saveHead stmt.site tok stmt) s cmd t ↔ _
  simp [Stated,reads_bind,saveHead_iff,command_iff,and_assoc,exists_and_left,eq_comm]
  constructor
  · rintro ⟨_,u,h,rfl,eq⟩; exact ⟨u,h,eq⟩
  · rintro ⟨u,h,eq⟩; exact ⟨_,u,h,rfl,eq⟩

end ViveProofs.Parser.Commands
