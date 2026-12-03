-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Choices
import Vive.Compiler.Correspondence.Continuations
import Vive.Compiler.Correspondence.OperandHistory

/-! Follow an actual condition from a particular visit, preserving
    the lexical positions and events of each evaluated operand. -/
namespace Vive.Compiler.Correspondence.Framed.Condition
open Core (RunPolicy CheckedProc)
open Core.Reference (Slots)
open Frame.Order (Physical SourceTick Performs Continuation Actual Reached Event)

structure Context where
  program : Frame.Order.Program
  proc : CheckedProc
  policy : RunPolicy
  input : Slots
  width : input.size = proc.decl.slots.length
  order : Frame.Order.Valid program proc
  held : ∀ r ∈ program.script.reads, r.Valid program proc.decl.slots.length

structure Position where
  index : Nat
  pc : Nat
  slots : Slots
  events : List Event

namespace Context

abbrev Seen (c : Context) (s : Position) :=
  Actual c.program.graph c.proc c.policy c.input s.pc s.slots s.events ∧ Reached c.program c.proc s.index s.pc

abbrev Rest (c : Context) (s : Position) :=
  Continuation c.program.graph c.proc c.policy s.pc s.slots s.events

abbrev PhysicalAt (c : Context) (a b : Position) :=
  Physical c.program.graph c.proc c.policy a.pc a.slots a.events b.pc b.slots b.events

abbrev SourceAt (c : Context) (a b : Position) :=
  SourceTick c.program c.proc c.policy a.index a.slots a.events b.index b.slots b.events

/-- A paired step shares the actual slots and observation prefix. -/
structure Step (c : Context) (a b : Position) : Prop where
  physical : c.PhysicalAt a b
  source : c.SourceAt a b
  next : c.Seen b

theorem Seen.advance {c : Context} (h : c.Seen a)
    (step : Physical c.program.graph c.proc c.policy a.pc a.slots a.events pc slots log) :
    ∃ i, c.Step a ⟨i,pc,slots,log⟩ := by
  obtain ⟨i,where_,t⟩ := c.order.advance c.width h.1 h.2 step
  exact ⟨i,step,t,h.1.tick step,where_⟩

/-- The observation used to decide a branch is an actual source
    action with its status and reply, or a lexical jump. -/
def Outcome (c : Context) (a b : Position) : Option Bool → Prop
  | none => c.program.read a.index = some (.jump b.index) ∧ a.slots = b.slots ∧ a.events = b.events
  | some ok => ∃ op y n sample, c.program.read a.index = some (.step op y n) ∧
      Performs c.program.graph c.proc.decl c.policy a.slots op sample ok b.slots ∧
      b.index = (if ok then y else n) ∧ b.events = a.events ++ [sample]

end Context

namespace Leaf

def Exit (c : Context) (root : Tree Term) (l : Leaf) (a b : Position) (status : Option Bool) :=
  ∃ reply, c.Outcome a b reply ∧ l.answer a.index b.index reply = status ∧
    status.elim (¬root.Contains b.index) (fun value => b.index = l.next value)

private theorem allowed {c : Context} {l : Leaf} {a b : Position} (valid : l.Allowed root a.index b.index outcome)
    (reply : c.Outcome a b outcome) : l.term.2.Inside b.index ∨ ∃ value, Exit c root l a b value := by
  unfold Allowed at valid
  split at valid
  · rename_i v got
    exact .inr ⟨some v,outcome,reply,got,valid⟩
  · rename_i got
    exact valid.imp_right (fun ext => ⟨none,outcome,reply,got,ext⟩)

private theorem Valid.step {l : Leaf} {c : Context} {a b : Position}
    (valid : l.Valid root c.program) (inside : l.term.2.Inside a.index) (step : c.SourceAt a b) :
    l.term.2.Inside b.index ∨ ∃ value, Exit c root l a b value := by
  have guard_ := valid.outgoing inside
  obtain ⟨i,pc,s,log⟩ := a
  obtain ⟨j,next,x,ls⟩ := b
  cases step with
  | stay | localTransfer => exact .inl inside
  | jump hit =>
    simp only [hit,Outgoing] at guard_
    exact allowed (outcome := none) guard_ ⟨hit,rfl,rfl⟩
  | @act _ _ _ _ _ ok _ _ hit act =>
    simp only [hit,Outgoing] at guard_
    refine allowed (outcome := some ok) ?_ ⟨_,_,_,_,hit,act,rfl,rfl⟩
    cases ok with
    | false => exact guard_.2 (act.enabled rfl)
    | true => exact guard_.1

/-- An operand prefix can contain calls, local rearrangements or
    nested tests, entirely within that operand's own source interval. -/
inductive Inside (c : Context) (leaf : Leaf) (start : Position) : Position → Prop
  | entry (seen : c.Seen start) (at_ : start.index = leaf.term.2.first) (inside : leaf.term.2.Inside start.index) :
      Inside c leaf start start
  | next (past : Inside c leaf start a) (step : c.Step a b) (inside : leaf.term.2.Inside b.index) :
      Inside c leaf start b

theorem Inside.seen {c : Context} (h : Inside c l a b) : c.Seen b := by
  cases h with
  | entry v => exact v
  | next _ st => exact st.next

theorem Inside.location {l : Leaf} (h : Inside c l a b) : l.term.2.Inside b.index := by
  cases h <;> assumption

inductive Run (c : Context) (root : Tree Term) (l : Leaf) (start : Position) : Option Bool → Position → Prop
  | exit (past : Inside c l start a) (step : c.Step a b) (found : Exit c root l a b status) :
      Run c root l start status b
  | returned (past : Inside c l start a) (hit : c.proc.code[a.pc]? = some (.ret ok)) :
      Run c root l start none a

theorem Run.seen {c : Context} (run : Run c root l start status b) : c.Seen b := by
  cases run with
  | exit _ step => exact step.next
  | returned h => exact h.seen

/-- When the operand ends with a designated comparison, recover its
    exact lexical visit and performed action. Its status, with the
    specified polarity, is the answer used by the enclosing condition. -/
theorem Run.tested {l : Leaf} (test : l.term.2.test? = some (i,rev)) (ran : Run c root l start (some v) b) :
    ∃ a ok, Inside c l start a ∧ c.Step a b ∧ a.index = i ∧ c.Outcome a b (some ok) ∧ xor rev ok = v := by
  cases ran with
  | exit past step found =>
    obtain ⟨reply,obs,h,_⟩ := found
    obtain ⟨at_,ok,rfl,eq⟩ := (l.comparison test).mp h
    exact ⟨_,ok,past,step,at_,obs,eq⟩

private theorem Valid.prefix {l : Leaf} {c : Context} {a : Position}
    (valid : l.Valid root c.program) (known : c.Seen a) (at_ : a.index = l.term.2.first)
    (ran : c.Rest a pc slots log) :
    (∃ i, Inside c l a ⟨i,pc,slots,log⟩) ∨ ∃ status b, Run c root l a status b ∧ c.Rest b pc slots log := by
  induction ran with
  | here => exact .inl ⟨a.index,.entry known at_ (at_ ▸ ⟨Nat.le_refl _,valid.1⟩)⟩
  | next h st ih =>
    rcases ih with ⟨i,past⟩ | ⟨status,b,done,remaining⟩
    · obtain ⟨j,t⟩ := past.seen.advance st
      rcases valid.step past.location t.source with inside | ⟨v,end_⟩
      · exact .inl ⟨_,.next past t inside⟩
      · exact .inr ⟨_,_,.exit past t end_,.here⟩
    · exact .inr ⟨_,_,done,remaining.next st⟩

theorem Valid.run {l : Leaf} {c : Context} {a : Position}
    (valid : l.Valid root c.program) (known : c.Seen a) (at_ : a.index = l.term.2.first)
    (ran : c.Rest a pc slots log) (ret : c.proc.code[pc]? = some (.ret ok)) :
    ∃ status b, Run c root l a status b ∧ c.Rest b pc slots log := by
  rcases valid.prefix known at_ ran with ⟨i,h⟩ | done
  · exact ⟨_,_,.returned h ret,.here⟩
  · exact done

end Leaf
end Vive.Compiler.Correspondence.Framed.Condition
