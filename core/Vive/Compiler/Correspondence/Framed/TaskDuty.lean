-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Consumption
import Vive.Compiler.Correspondence.Lifetimes
import Vive.Core.Reference.SlotTransfer

namespace Vive.Compiler.Correspondence.Framed.TaskDuty
open Core Reference
open Frame.Order (Actual Event Performs)

structure Ticket where
  slot : Nat
  results : List Nat
  sender : Option String

inductive Mark where
  | reply | issue | consume
  deriving DecidableEq, Hashable

private def Mark.next : Mark → Mark
  | .reply => .issue
  | .issue => .consume
  | .consume => .reply

/-- Project a successful call with non-window result positions and the two
    zero-field operations on the ticket. -/
def Ticket.signal (x : Ticket) (op : Op) (ok : Bool) : Option Mark :=
  match op with
  | .call name _ args ws =>
    if ok && some name == x.sender && x.results.all (fun i =>
        args.contains i && ws.all (fun w => args[w.position]? != some i))
    then some .reply else none
  | .pack i [] => if i == x.slot then some .issue else none
  | .unpack i [] => if i == x.slot then some .consume else none
  | _ => none

theorem marked_success {x : Ticket} (mark : x.signal op ok = some event)
    (ran : Performs graph dec policy s op sample ok t) : ok = true := by
  have eq : ok = true ∨ op = .pack x.slot [] ∨ op = .unpack x.slot [] := by
    unfold Ticket.signal at mark
    split at mark <;> simp_all
  rcases eq with yes | rfl | rfl
  · exact yes
  all_goals cases ran <;> first
    | contradiction
    | rename_i run; exact (runOp_outcome run).resolve_right (by intro h; contradiction)
    | rename_i scheduled; cases scheduled

/-- A sample records slot reads, including any absent values. -/
abbrev Payload := List (Result Value)

def Ticket.contents (x : Ticket) (s : Slots) : Payload := x.results.map (liveAt s)

private theorem Ticket.unchanged (x : Ticket) (ran : Performs graph dec policy s op sample ok t)
    (stable : x.results.all (Frame.Homes.stable op)) : x.contents t = x.contents s := by
  apply List.map_congr_left
  intro i member
  exact Frame.Lifetime.unchanged (key:=.reg i) ran (List.all_eq_true.mp stable _ member)

/-- State is the next required mark. A result write between reply and
    consumption invalidates the sequence for this visit. -/
def advance (x : Ticket) (op : Op) (ok : Bool) (state : Option Mark) : Option Mark :=
  if state != some .reply && !x.results.all (Frame.Homes.stable op) then none else
  match x.signal op ok with
  | none => state
  | some b => if state = some b then some b.next else none

def flow (x : Ticket) : Consumer (Option Mark) :=
  ⟨x.slot,some .reply,advance x,(· == some .reply)⟩

def returned (q : CheckedProc) (pc : Nat) := (q.code[pc]? : Option Instr) matches some (.ret _)

/-- Dead branches can retain a ticket while omitting its call. With no
    sender the monitor can certify only paths with no events. -/
def Ticket.localCall (x : Ticket) (g : Checked) :=
  x.sender.all fun name => (g.findProc? name).any (·.decl.nativeLeaf.isNone)

structure Settled (x : Ticket) (g : Checked) (q : CheckedProc) : Prop where
  ordinary : x.localCall g
  slots : ∀ i ∈ x.results, i < q.decl.slots.length
  order : ∀ pc state, (flow x).Seen g q pc state → returned q pc = true → (flow x).ready state = true

def certify (x : Ticket) (g : Checked) (q : CheckedProc) : Result (PLift (Settled x g q)) := do
  if h : x.localCall g ∧ ∀ i ∈ x.results, i < q.decl.slots.length then
    let order ← (flow x).checkAt g q (returned q) "missing task reply, unpaired observation or overwritten result"
    return ⟨⟨h.1,h.2,order.down⟩⟩
  else throw "invalid task dispatcher or result slot"

/-- The dispatcher returned. Restoring saved windows does not change
    any of the non-window result positions passed back to this caller. -/
theorem Settled.origin (set : Settled x g q) (mark : x.signal op ok = some .reply)
    (ran : Performs g q.decl policy s op sample ok t) (width : s.size = q.decl.slots.length) :
    ∃ name ts args ws values parents worker supply pc slots,
      x.sender = some name ∧ op = .call name ts args ws ∧
      sample = .returned (Frame.Order.invocation s name ts args ws) true (restoreParents parents slots) ∧
      prepareCall s args ws = .ok (some (values,parents)) ∧ g.findProc? name = some worker ∧
      Provider.History g policy supply worker (entrySlots worker values) pc slots ∧
      worker.code[pc]? = some (.ret true) ∧ ∀ i ∈ x.results, ∃ j,
        Analysis.ListCounts.Last args i j ∧ t[i]? = some slots[j]! := by
  have yes := marked_success mark ran
  unfold Ticket.signal at mark
  split at mark
  next name ts args ws =>
    simp only [yes,Bool.true_and] at mark
    split at mark <;> try contradiction
    rename_i matched
    obtain ⟨same,valid⟩ := Bool.and_eq_true_iff.mp matched
    have sender : x.sender = some name := (eq_of_beq same).symm
    have found := set.ordinary
    obtain ⟨w,hit,plain⟩ : ∃ w, g.findProc? name = some w ∧ w.decl.nativeLeaf = none := by
      unfold Ticket.localCall at found
      rw [sender] at found
      change (g.findProc? name).any _ = true at found
      cases picked : g.findProc? name <;> rw [picked] at found
      · contradiction
      · exact ⟨_,rfl,by simpa using found⟩
    cases ran with
    | primitive bad => simp [runOp] at bad
    | scheduled bad => cases bad
    | denied _ | declined _ => contradiction
    | returned reply =>
      cases yes
      obtain ⟨a,p,c,n,r,ready,process,exit_,rfl⟩ := reply.worker hit plain
      refine ⟨_,_,_,_,_,_,_,_,_,_,sender,rfl,rfl,ready,hit,process,exit_,?_⟩
      intro i in_
      obtain ⟨seen,away⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid i in_)
      obtain ⟨j,last⟩ := Analysis.ListCounts.Last.exists_of_mem (show i ∈ args by simpa using seen)
      refine ⟨j,last,?_⟩
      have intact : ∀ w ∈ ws, w.position ≠ j := by
        intro u inside eq
        have sep := List.all_eq_true.mp away _ inside
        simp [eq,last.1] at sep
      change (SlotTransfer.restored s args _)[i]? = _
      rw [SlotTransfer.restored_at last (width ▸ set.slots i in_), restore_plain_value ready intact]
  all_goals first | contradiction | split at mark <;> contradiction

def Ticket.sample (x : Ticket) (op : Op) (ok : Bool) (s : Slots) : List (Mark × Payload) :=
  (x.signal op ok).toList.map (·, x.contents s)

/-- Record the result slots after each marked instruction in the caller's history. -/
inductive History (x : Ticket) (g : Checked) (q : CheckedProc) (policy : RunPolicy) (initial : Slots) :
    Nat → Slots → List Event → List (Mark × Payload) → Prop where
  | start : History x g q policy initial 0 initial [] []
  | jump (prior : History x g q policy initial pc s log labels)
      (hit : q.code[pc]? = some (.jump dst)) :
      History x g q policy initial dst s log labels
  | act (prior : History x g q policy initial pc s log labels)
      (hit : q.code[pc]? = some (.step op y n))
      (ran : Performs g q.decl policy s op event ok t) :
      History x g q policy initial (if ok then y else n) t (log ++ [event])
        (labels ++ x.sample op ok t)

theorem recorded (x : Ticket) (run : Actual g q policy initial pc s events) :
    ∃ labels, History x g q policy initial pc s events labels := by
  induction run with
  | start => exact ⟨[],.start⟩
  | jump _ hit ih => obtain ⟨_,h⟩ := ih; exact ⟨_,.jump h hit⟩
  | act _ hit ran ih => obtain ⟨_,h⟩ := ih; exact ⟨_,.act h hit ran⟩
  | localTransfer _ no => contradiction

def triples (rows : List Payload) := rows.flatMap fun v => [(Mark.reply,v),(.issue,v),(.consume,v)]

private def pattern (rows : List Payload) (expected : Mark) (v : Payload) :=
  triples rows ++ match expected with
    | .reply => []
    | .issue => [(.reply,v)]
    | .consume => [(.reply,v),(.issue,v)]

private theorem extend {x : Ticket} (ran : Performs graph dec policy s op event ok t)
    (well : ∀ b, st = some b → ∃ rows, xs = pattern rows b (x.contents s)) :
    ∀ b, advance x op ok st = some b → ∃ rows, xs ++ x.sample op ok t = pattern rows b (x.contents t) := by
  intro b step
  unfold advance at step
  split at step
  · contradiction
  rename_i safe
  have same (pending : st ≠ some .reply) : x.contents t = x.contents s :=
    x.unchanged ran (by simpa [pending] using safe)
  cases hit : x.signal op ok with
  | none =>
    simp [hit] at step
    obtain ⟨rows,rfl⟩ := well b step
    refine ⟨rows,?_⟩
    cases b
    · simp [Ticket.sample,hit,pattern]
    all_goals simp [Ticket.sample,hit,pattern,same (by simp [step])]
  | some k =>
    simp only [hit] at step
    split at step
    · rename_i before
      cases Option.some.inj step
      obtain ⟨rows,rfl⟩ := well k before
      cases k
      · exact ⟨rows,by simp [Ticket.sample,hit,pattern,Mark.next]⟩
      · exact ⟨rows,by simp [Ticket.sample,hit,pattern,Mark.next,same (by simp [before])]⟩
      · refine ⟨rows ++ [x.contents s],?_⟩
        simp [Ticket.sample,hit,pattern,Mark.next,triples,same (by simp [before]),List.append_assoc]
    · contradiction

private theorem track (h : History x g q policy init pc s events labels) :
    ∃ st, (flow x).Seen g q pc st ∧ ∀ b, st = some b → ∃ rows, labels = pattern rows b (x.contents s) := by
  induction h with
  | start =>
    refine ⟨_, .initial, ?_⟩
    intro b hb
    cases Option.some.inj hb
    exact ⟨[],rfl⟩
  | jump _ hit ih => obtain ⟨_,seen,shape⟩ := ih; exact ⟨_,seen.jump hit,shape⟩
  | act _ hit ran ih => obtain ⟨_,seen,shape⟩ := ih; exact ⟨_,seen.act hit ran,extend ran shape⟩

/-- An ordinary return completes every reply, issue and consumption in order. -/
theorem Settled.once (ready : Settled x g q) (ret : q.code[pc]? = some (.ret ok))
    (h : History x g q policy init pc s events labels) :
    ∃ rows, labels = triples rows := by
  obtain ⟨st,seen,shape⟩ := track h
  have done := ready.order pc st seen (by simp [returned,ret])
  have free : st = some .reply := by simpa [flow] using done
  simpa [pattern] using shape .reply free

end Vive.Compiler.Correspondence.Framed.TaskDuty
