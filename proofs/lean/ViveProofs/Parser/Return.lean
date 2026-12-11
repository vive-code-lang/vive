-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Update

/-! A match statement with an omitted block admits a terminal return.
    In a returned match each expression becomes a return at its arrow
    location. Statement-head collection preserves both authored sites. -/
namespace ViveProofs.Parser.Commands
open Vive.Surface

def remember (site : Site) (tok : Token) (s : Cursor) :=
  if s.recordHeads then {s with statementHeads := s.statementHeads.insert (site.line,site.column) tok} else s

theorem remembered (site : Site) (tok : Token) (s : Cursor) : Span s (remember site tok s) := by
  unfold remember
  split
  · exact ⟨rfl,Nat.le_refl _⟩
  · exact .refl

def saveHead (site : Site) (tok : Token) (value : α) : Parse α := do
  if (← get).recordHeads then
    modify fun s => {s with statementHeads := s.statementHeads.insert (site.line,site.column) tok}
  return value

theorem saveHead_iff {x : α} : Reads (saveHead site tok x) s v t ↔ x = v ∧ remember site tok s = t := by
  have h (site : Site) (tok : Token) (x : α) (s : Cursor) : saveHead site tok x s = .ok x (remember site tok s) := by
    simp only [saveHead,remember,bind,EStateM.bind,get,getThe,MonadStateOf.get,EStateM.get]
    split <;> rfl
  simp [Reads,h]

theorem locatedStatement_iff :
    Reads (Vive.Surface.Parser.locatedStatement tok cmd) s x t ↔
      cmd = x ∧ remember cmd.site tok s = t := saveHead_iff

abbrev StmtArm := Token × Array Token × Array Stmt

def ReturnedBody (p : Parts) : ArmBody StmtArm := fun tag names arrow s item t =>
  ∃ e u, p.value s e u ∧ (token u).text = ";" ∧ item = (tag,names,#[.ret arrow.toSite (some e)]) ∧
    t = remember arrow.toSite arrow (advance u)

def BranchBody (p : Parts) : ArmBody StmtArm := fun tag names _ s item t =>
  ((token s).text = "{" ∧ ∃ body, p.body s body t ∧ item = (tag,names,body)) ∨
  ((token s).text = "return" ∧ ∃ stmt, p.stmt s stmt t ∧ item = (tag,names,#[stmt]))

def Matched (p : Parts) (arm : ArmBody StmtArm) (s : Cursor) (x : Stmt) (t : Cursor) :=
  ∃ value u arms, p.value (advance s) value u ∧ Arms arm u arms t ∧ x = .matchValue (token s) value arms

/-- The result after a return marker. A direct match returns in each arm. -/
inductive Returned (p : Parts) (head : Token) (s : Cursor) : Stmt → Cursor → Prop
  | value (val : (token s).text ≠ "match") (expr : p.value s e u) (semi : (token u).text = ";") :
      Returned p head s (.ret head.toSite (some e)) (advance u)
  | matched (kw : (token s).text = "match") (node : Matched p (ReturnedBody p) s cmd u)
      (semi : (token u).text = ";") : Returned p head s cmd (advance u)

inductive Return (p : Parts) (s : Cursor) : Stmt → Cursor → Prop
  | bare (semi : (token (advance s)).text = ";") : Return p s (.ret (token s).toSite none) (advance (advance s))
  | result (nonempty : (token (advance s)).text ≠ ";") (read : Returned p (token s) (advance s) x t) :
      Return p s x t

theorem Change.returnedBody (f : Change p q lo hi) (tag names arrow) :
    Lifts (ReturnedBody p tag names arrow) (ReturnedBody q tag names arrow) lo hi := by
  rintro s x t ⟨e,u,val,semi,eq,rfl⟩
  exact ((f.value val).after (Span.advance.trans (remembered _ _ _))).map fun h => ⟨e,u,h,semi,eq,rfl⟩

theorem Change.branchBody (f : Change p q lo hi) (tag names arrow) :
    Lifts (BranchBody p tag names arrow) (BranchBody q tag names arrow) lo hi := by
  rintro s x t (⟨kw,v,body,eq⟩ | ⟨kw,v,stmt,eq⟩)
  · exact (f.body body).map fun h => .inl ⟨kw,v,h,eq⟩
  · exact (f.stmt stmt).map fun h => .inr ⟨kw,v,h,eq⟩

theorem Change.matched {body body' : ArmBody StmtArm} (f : Change p q (advance lo) hi)
    (item : ∀ tag names arrow, Lifts (body tag names arrow) (body' tag names arrow) (advance lo) hi) :
    Lifts (Matched p body) (Matched q body') lo hi := by
  rintro s x t ⟨value,u,arms,subj,vals,eq⟩
  exact (f.value subj).lead.seq (Lifts.arms item vals) fun a b => ⟨value,u,arms,a,b,eq⟩

theorem Change.returned (f : Change p q lo hi) :
    Lifts (Returned p head) (Returned q head) lo hi := by
  intro s x t h
  cases h with
  | value val expr semi => exact ((f.value expr).after .advance).map fun e => .value val e semi
  | matched kw node semi =>
    have later : Change p q (advance lo) hi :=
      ⟨Lifts.later (p := p.value) (q := q.value) f.value,
       Lifts.later (p := p.body) (q := q.body) f.body,
       Lifts.later (p := p.stmt) (q := q.stmt) f.stmt⟩
    exact ((later.matched later.returnedBody node).after .advance).map fun m => .matched kw m semi

theorem Change.returns (f : Change p q (advance lo) hi) :
    Lifts (Return p) (Return q) lo hi := by
  intro s x t h
  cases h with
  | bare semi => exact .known (Span.advance.trans .advance) (.bare semi)
  | result no read => exact (f.returned read).lead.map fun expr => .result no expr

private theorem returnedBody_iff (tag names arrow s x t) :
    Reads (do
      let result ← expression
      expect ";"
      let arm ← Vive.Surface.Parser.locatedStatement arrow (.ret arrow.toSite (some result))
      return (tag,names,#[arm])) s x t ↔ ReturnedBody current tag names arrow s x t := by
  simp [reads_bind,locatedStatement_iff,Stmt.site,ReturnedBody,current,and_assoc,exists_and_left,eq_comm]
  simp only [and_comm]

private def readBranch (tag : Token) (payload : Array Token) (_arrow : Token) : Parse StmtArm := do
  let body ← if (← peek).text == "{" then block else do
    unless (← peek).text == "return" do
      syntaxError (← peek) "expected a block or explicit return after '=>'"
    let terminal ← statement
    pure #[terminal]
  return (tag,payload,body)

private theorem branchBody_iff (tag names arrow s x t) :
    Reads (readBranch tag names arrow) s x t ↔ BranchBody current tag names arrow s x t := by
  unfold readBranch BranchBody
  simp only [reads_bind,reads_peek,reads_ite,reads_syntaxError,reads_pure,
    and_assoc,exists_and_left,exists_eq_left']
  simp [current,and_assoc,exists_and_left]
  by_cases ret : (token s).text = "return" <;> simp [ret,eq_comm]

theorem matched_iff (kw : (token s).text = "match") :
    Reads (statementFrom (token s)) s x t ↔ Matched current (BranchBody current) s x t := by
  rw [statementFrom.eq_def,kw]
  change Reads (do
    discard take
    let e ← expression
    let arms ← Vive.Surface.Parser.matchArms readBranch
    return .matchValue (token s) e arms) s x t ↔ _
  simp [Matched,current,reads_bind,reads_discard,matchArms_iff branchBody_iff,and_assoc,exists_and_left,eq_comm]

theorem returned_iff :
    Reads (Vive.Surface.Parser.returned head expression) s x t ↔ Returned current head s x t := by
  unfold Vive.Surface.Parser.returned
  simp only [reads_bind,reads_ite,reads_peek,reads_take,reads_pure,reads_expect,
    matchArms_iff returnedBody_iff,and_assoc,exists_and_left,exists_eq_left']
  simp [and_assoc,exists_and_left]
  constructor
  · rintro (⟨hit,_,_,value,_,_,arms,semi,rfl,rfl⟩ | ⟨no,_,_,expr,semi,rfl,rfl⟩)
    · exact .matched hit ⟨_,_,_,value,arms,rfl⟩ semi
    · exact .value no expr semi
  · intro h
    cases h with
    | value no expr semi => exact .inr ⟨no,_,_,expr,semi,rfl,rfl⟩
    | matched hit node semi =>
      obtain ⟨_,_,_,value,arms,rfl⟩ := node
      exact .inl ⟨hit,_,_,value,_,_,arms,semi,rfl,rfl⟩

theorem return_iff (kw : (token s).text = "return") :
    Reads (statementFrom (token s)) s x t ↔ Return current s x t := by
  rw [statementFrom.eq_def,kw]
  simp only
  simp only [reads_bind,accept_bind,reads_discard,reads_take,reads_ite,reads_pure,returned_iff,
    and_assoc,exists_and_left,exists_eq_left']
  simp [and_assoc,exists_and_left]
  constructor
  · rintro (⟨no,val⟩ | ⟨semi,rfl,rfl⟩)
    · exact .result no val
    · exact .bare semi
  · intro h
    cases h with
    | result no read => exact .inl ⟨no,read⟩
    | bare semi => exact .inr ⟨semi,rfl,rfl⟩

end ViveProofs.Parser.Commands
