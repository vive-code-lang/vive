-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Mark
import Vive.Core.Reference.Library.Dialogue.Scheduled.Probe
import Vive.Core.Reference.Library.TaskGroup.Claim.Certificate

/-! The job and its original index are stable inputs to the
    reservation. The claim samples the shared arena only at
    its own instruction, after any earlier worker turns. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled

open Interleaving.CallTree (Eval Observe Selection)
open Interleaving.Hosted (Driver)
open Dialogue (Exchange)
variable {d : Driver σ}

open Claim (Request Sample State env reader)
open Dialogue.Scheduled (Terminal scan entry?)
open Adapter (site)
variable {q : CheckedProc}

def outcome (r : Request) (ok : Bool) := if ok then r.obtained else r.args

def Claimed (r : Request) (xs : List Mark) (ok : Bool) (slots : Slots) :=
  xs = (if r.more then [.claim r.pool r.index ok] else []) ∧ (ok → r.more) ∧ Prefix (outcome r ok) slots

private def after (s : Claim.State) (d : Nat) (ok : Bool) := if ok then s.set! d (.word (.ref .index)) else s

abbrev Leaf (init : Bool) (p : Checked) (q : CheckedProc) (cells : Claim.State) (dst y n : Nat) (ok : Bool) :=
  Terminal (@Claim.env true init) p (Adapter.site (@Claim.env true init) q (if ok then y else n) (after cells dst ok))
    ok (Claim.output ok)

private theorem result {more : Bool} {x : Sample more init} : (Claim.env x).slots (Claim.output ok) = outcome x.val ok := by cases ok <;> rfl

private theorem effect {x : Sample true init} {s : Claim.State}
    (from_ : s.object? pool = some .arena) (at_ : s.number? i = some (.ref .index))
    (act : Interleaving.CallTree.Change x.val.policy decl ((env x).slots s) m (.destination (.claim dst pool i)) out) :
    out.slots = (env x).slots (after s dst out.ok) ∧
      observe.operation (.destination (.claim dst pool i)) ((env x).slots s) m out = [.claim x.val.pool x.val.index out.ok] := by
  let r := {x.val with memory := m}
  have more : r.more := x.property.1
  have pos : readArg ((env x).slots s) i = .ok x.val.index := (env x).arg at_
  have src : liveAt ((env x).slots s) pool = .ok (Claim.view x.val.pool) := (env x).held from_
  have arena_ : Reference.arena ((env x).slots s) pool = .ok x.val.pool := by
    simp [Reference.arena,src,Claim.view,bind,Except.bind,pure,Except.pure]
  constructor
  · have raw := Claim.reserve (dst := dst) r more src pos
    have eq := Except.ok.inj (act.destination.symm.trans raw)
    rw [eq]
    cases r.ok <;> simp only [after,Bool.false_eq_true,↓reduceIte,Adapter.Env.put]; rfl
  · simp [observe,instruction,Interleaving.CallTree.portable,arena_,pos]

private theorem next_ {s : Claim.State} (here : q.code[pc]? = some (.step (.destination (.claim dst pool i)) y n))
    (from_ : s.object? pool = some .arena) (at_ : s.number? i = some (.ref .index))
    (leaves : ∀ ok, Leaf init p q s dst y n ok) {x : Sample true init}
    (ran : Eval observe d p x.val.policy (Adapter.site (@env true init) q pc s x) log tag slots) :
    Claimed x.val log tag slots := by
  obtain ⟨m,out,xs,op,rfl,rest⟩ := ran.effect here rfl
  obtain ⟨placed,mark⟩ := effect from_ at_ op
  rw [placed] at rest
  obtain ⟨rfl,rfl,done_⟩ := leaves out.ok quiet x rest
  rw [result] at done_
  refine ⟨?_,fun _ => x.property.1,done_⟩
  rw [x.property.1,if_pos rfl,List.append_nil]
  exact mark

def ClaimPath (p : Checked) (q : CheckedProc) (more init : Bool) :=
  ∀ {σ : Type} {d : Driver σ} {log tag slots} (x : Sample more init),
    run d p x.val.policy q x.val.args log tag slots → Claimed x.val log tag slots

private def empty? (p : Checked) (q : CheckedProc) : Option (PLift (ClaimPath p q false false)) := do
  let pre ← entry? (reader false false p) q Claim.inputs
  let finish ← pre.exit? false Claim.inputs
  return ⟨fun x run => by
    obtain ⟨rfl,rfl,seen⟩ := finish.down quiet x run
    exact ⟨by simp [x.property.1],(fun h => by cases h),seen⟩⟩

private def positive? (init : Bool) (p : Checked) (q : CheckedProc) : Option (PLift (ClaimPath p q true init)) := do
  let r := reader true init p
  let pre ← entry? r q Claim.inputs
  match here : q.code[pre.pc]? with
  | some (.step (.destination (.claim dst pool i)) y n) =>
    if h : pre.slots.object? pool = some .arena ∧ pre.slots.number? i = some (.ref .index) then
      let tail := fun ok => scan r q q.code.size (if ok then y else n) (after pre.slots dst ok)
      let yes ← (tail true).exit? true (Claim.output true)
      let no ← (tail false).exit? false (Claim.output false)
      have paths : ∀ ok, Leaf init p q pre.slots dst y n ok := fun | true => yes.down | false => no.down
      return ⟨fun x run => next_ here h.1 h.2 paths (pre.reaches quiet x run)⟩
    else none
  | _ => none

def Claimable (p : Checked) (q : CheckedProc) :=
  ∀ {σ : Type} {d : Driver σ} {log tag slots} (r : Request), run d p r.policy q r.args log tag slots → Claimed r log tag slots

def claimable? (p : Checked) (q : CheckedProc) : Option (PLift (Claimable p q)) := do
  let empty ← empty? p q
  let unavailable ← positive? false p q
  let possible ← positive? true p q
  return ⟨fun r ran => by
    cases more : r.more
    · exact empty.down ⟨r,more,by simp [Request.ok,more]⟩ ran
    cases ok : r.ok
    · exact unavailable.down ⟨r,more,ok⟩ ran
    · exact possible.down ⟨r,more,ok⟩ ran⟩

end Vive.Core.Reference.Library.TaskGroup.Scheduled
