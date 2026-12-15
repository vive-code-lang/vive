-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.TaskDuty.Dispatch

namespace Vive.Compiler.Correspondence.Framed.TaskDuty
open Core Reference
open Frame.Order (Actual Event Performs)

structure Ticket where
  slot : Nat
  results : List Nat
  sender : Option (String × List Nat)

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
    if ok && some (name,args) == x.sender && Relay.plain x.results args ws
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

/-- A dead scope has no sender. Its monitor can only prove an empty
    sequence. A scope with results must trace them through its dispatcher. -/
def Origins (generated : Proc → Bool) (x : Ticket) (g : Checked) (q : CheckedProc) :=
  ∀ call, x.sender = some call → ∃ r : Relay g q x.results, r.address = call ∧
    (x.results ≠ [] → generated r.worker.decl ∧ Relay.Origin g generated r.worker r.fields)

structure Settled (generated : Proc → Bool) (x : Ticket) (g : Checked) (q : CheckedProc) : Prop where
  origins : Origins generated x g q
  order : ∀ pc state, (flow x).Seen g q pc state → returned q pc = true → (flow x).ready state = true

private def origins (generated : Proc → Bool) (x : Ticket) (g : Checked) (q : CheckedProc) :
    Result (PLift (Origins generated x g q)) :=
  match sender : x.sender with
  | none => .ok ⟨by intro _ h; rw [sender] at h; cases h⟩
  | some a => do
    let some ⟨r,match_⟩ := Relay.resolve g q x.results a | throw "missing task dispatcher"
    have pick : ∀ call, x.sender = some call → r.address = call :=
      fun _ eq => match_.trans (Option.some.inj (sender.symm.trans eq))
    if empty : x.results = [] then
      return ⟨fun a eq => ⟨r,pick a eq,fun no => (no empty).elim⟩⟩
    if gate : generated r.worker.decl then
      let role ← Relay.follow g generated r.worker r.fields g.procs.length
      return ⟨fun a eq => ⟨r,pick a eq,fun _ => ⟨gate,role.down⟩⟩⟩
    else throw "missing scoped worker"

def certify (generated : Proc → Bool) (x : Ticket) (g : Checked) (q : CheckedProc) :
    Result (PLift (Settled generated x g q)) := do
  let order ← (flow x).checkAt g q (returned q) "missing task reply, unpaired observation or overwritten result"
  let calls ← origins generated x g q
  return ⟨⟨calls.down,order.down⟩⟩

/-- Follow a reply through the nested dispatchers to a single worker's
    fresh outputs, even when the caller restores input windows. -/
theorem Settled.origin (set : Settled generated x g q) (mark : x.signal op ok = some .reply)
    (ran : Performs g q.decl policy s op sample ok t) (width : s.size = q.decl.slots.length) :
    ∃ (r : Relay g q x.results) (d : Relay.Done g policy r.worker),
      x.sender = some r.address ∧ r.Sent s op sample d ∧ r.Received t d.slots ∧
      (x.results ≠ [] → ∃ (worker : CheckedProc) (fields : List Nat) (last : Relay.Done g policy worker),
        generated r.worker.decl ∧ Relay.Trail g policy generated r.worker r.fields d worker fields last ∧
        Relay.fresh worker fields ∧ Relay.image x.results t = Relay.image fields last.slots) := by
  unfold Ticket.signal at mark
  split at mark
  next name ts args ws =>
    split at mark <;> try contradiction
    rename_i matched
    simp only [Bool.and_eq_true,beq_iff_eq] at matched
    obtain ⟨⟨yes,sender⟩,away⟩ := matched
    obtain ⟨r,address,child⟩ := set.origins _ sender.symm
    have responds : r.matchesReply (.call name ts args ws) ok := by
      simpa only [Relay.matchesReply,yes,address,beq_self_eq_true,Bool.true_and] using away
    obtain ⟨d,sent,got⟩ := Relay.received responds ran width
    refine ⟨r,d,by rw [address,sender],sent,got,fun present => ?_⟩
    obtain ⟨gate,target,fields,fresh_,followed⟩ := child present
    obtain ⟨last,trail⟩ := followed policy d
    exact ⟨target,fields,last,gate,trail,fresh_,got.values.trans trail.values⟩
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
theorem Settled.once (ready : Settled generated x g q) (ret : q.code[pc]? = some (.ret ok))
    (h : History x g q policy init pc s events labels) :
    ∃ rows, labels = triples rows := by
  obtain ⟨st,seen,shape⟩ := track h
  have done := ready.order pc st seen (by simp [returned,ret])
  have free : st = some .reply := by simpa [flow] using done
  simpa [pattern] using shape .reply free

end Vive.Compiler.Correspondence.Framed.TaskDuty
