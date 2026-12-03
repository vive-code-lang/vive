-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.History
import Vive.Core.Typing.Rules
import Vive.Compiler.Service
import Vive.Model.Scheduler

/-! VC-009 and VC-010. Transaction instructions in the Core Reference
interpreter. Each step uses the configured delivery, acknowledgment and
cancellation inputs. Reconciliation treats the application count as
authoritative. The grant at the selected continuation describes the handle
and the updated shared transaction. -/

namespace ViveProofs.Protocols.Reference

open Vive
open Vive.Core.Reference.Scheduler (Activation World)
open Vive.Runtime.Service (RunOptions)
open Vive.ProtocolLibrary (Op Local Global)

structure Reply where
  branch : Bool
  handle : Local
  store : Global

/-- Delivery updates the external count. An acknowledgment selects the
successful arm only for a delivered submission. A cancellation poll chooses
a continuation while retaining the handle. Finishing consumes the handle
and records its terminal action. -/
def reply (cfg : RunOptions) (op : Op) (a : Activation) (w : World) : Option Reply := do
  let handle ← a.held.2.2
  let store := w.protocols.2.2
  match op, handle with
  | .poll, _ => some ⟨!cfg.cancel, handle, store⟩
  | .invoke .submit, some _ =>
    some ⟨cfg.deliver && cfg.ack, handle,
      {store with applied := if cfg.deliver then store.applied + 1 else store.applied}⟩
  | .invoke .reconcile, some _ => some ⟨decide (0 < store.applied), handle, store⟩
  | .invoke .abandon, some _ => some ⟨true, handle, store⟩
  | .finish outcome, some id =>
    let receipt : Resource.Receipt := ⟨id, match outcome with | .applied => .finish | .unapplied => .abort⟩
    some ⟨true, none, {store with receipts := receipt :: store.receipts}⟩
  | _, none => none

def Reply.resume (r : Reply) (a : Activation) (yes no : Nat) : Activation :=
  {a with frame := {a.frame with pc := if r.branch then yes else no}
          held := (([], a.held.1.2), a.held.2.1, some r.handle)}

def Reply.update (r : Reply) (w : World) : World :=
  {w with protocols := (w.protocols.1, w.protocols.2.1, r.store)}

def grants (a : Activation) : Standard.Local := (([], a.held.1.2), a.held.2)

private def event (cfg : RunOptions) : Standard.Event :=
  ((cfg.allocation, cfg.channelIO), 1, ⟨some ⟨cfg.deliver, cfg.ack⟩, cfg.cancel⟩)

private theorem primitive (cfg : RunOptions) (op : Op) (a : Activation) (w : World) (y n : Nat) :
    (Standard.runtime 1 Standard.ticket).prim (Std.Operation.transaction op).model
        (grants a) w.protocols (event cfg) =
      (reply cfg op a w).map
        (fun r => .next r.branch (grants (r.resume a y n)) (r.update w).protocols) := by
  obtain ⟨f, stack, ⟨base, pub, handle⟩, banks, saved⟩ := a
  cases handle with
  | none => rfl
  | some x =>
    cases op with
    | poll => cases x <;> rfl
    | invoke action => cases x <;> cases action <;> rfl
    | finish outcome => cases x <;> cases outcome <;> rfl

/-- Exact Reference dispatch at any transaction site. The frame's slots,
call stack, bank state, memory and other protocol stores are preserved. -/
theorem transaction_dispatch {a : Activation}
    (ins : a.frame.proc.code[a.frame.pc]? = some (.step (.protocol (.transaction op)) yes no)) :
    (Core.Reference.Scheduler.active p cfg policy a w).toOption =
      (reply cfg op a w).map
        (fun r => (.active (r.resume a yes no), r.update w)) := by
  simp only [Core.Reference.Scheduler.active, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    ins, Option.getD_some]
  unfold Core.Reference.Scheduler.runProtocol
  simp only [Std.ProtocolOp.model, pure_bind]
  have eq := primitive cfg op a w yes no
  simp only [Std.ProtocolOp.model, grants, event] at eq
  rw [eq]
  cases reply cfg op a w <;> rfl

/-- The grants at this instruction describe the running interpretation of
the FIFO, publication and transaction. The data machine owns the slots
separately, so the grant representation has an empty row list. -/
def Valid (table : Core.Typing.Grants) (id : Nat) (d : Standard.Territory)
    (a : Activation) (w : World) : Prop :=
  a.frame.pc < a.frame.proc.code.size ∧
    ∃ t, table[a.frame.pc]? = some t ∧
      (Standard.model 1 Standard.ticket id).rep d t (grants a) w.protocols ∧
      (Standard.model 1 Standard.ticket id).world w.protocols

/-- The grant judgment implies progress of a transaction instruction in the
Reference interpreter, including the refusal arm after a lost acknowledgment.
The selected continuation carries the next valid grant. The interpreter
supplies a network reply on each invocation. -/
theorem transaction_progress {a : Activation} {id : Nat}
    (typed : Core.Typing.WellTyped p entry notes) (member : a.frame.proc ∈ p.procs)
    (ins : a.frame.proc.code[a.frame.pc]? = some (.step (.protocol (.transaction op)) yes no))
    (cfg : RunOptions) (policy : Core.RunPolicy) :
    let table := notes.grants.getD a.frame.proc.decl.name {}
    Valid table id d a w →
      ∃ r, reply cfg op a w = some r ∧
        Core.Reference.Scheduler.active p cfg policy a w = .ok (.active (r.resume a yes no), r.update w) ∧
        Valid table id d (r.resume a yes no) (r.update w) := by
  intro table valid
  have required : Core.Typing.protocols p := by
    apply List.any_eq_true.mpr
    refine ⟨_, member, Bool.or_eq_true_iff.mpr (Or.inr ?_)⟩
    rw [Array.any_eq_true]
    obtain ⟨bound, found⟩ := Array.getElem?_eq_some_iff.mp ins
    exact ⟨a.frame.pc, bound, by simp [found]⟩
  have ctx : Core.Typing.Protocols p a.frame.proc table notes.faulty := typed.grants required _ member
  obtain ⟨pc, t, site, fit, world⟩ := valid
  obtain ⟨inst, lookup, auth⟩ := ctx.2.2 a.frame.pc (List.mem_range.mpr pc) t (by simp [site])
  rw [ins] at lookup
  cases Option.some.inj lookup
  obtain ⟨arms, ok, positive, negative⟩ := auth
  have law := Standard.laws 1 Standard.ticket id
  have step := law.primitive (e := event cfg) ok fit world
  simp only [Core.Typing.authority] at step
  rw [primitive cfg op a w yes no] at step
  cases got : reply cfg op a w with
  | none => simp [got] at step
  | some r =>
    rw [got] at step
    rcases step with wait | ⟨b, loc, g, u, move, arm, next, good, _⟩
    · cases wait
    cases move
    have arrives : Core.Typing.Arrives a.frame.proc table (if r.branch then yes else no) u := by
      cases flag : r.branch <;> simp only [Language.pick, flag, Bool.false_eq_true, ↓reduceIte] at arm ⊢
      · exact negative u (by simp [arm])
      · exact positive u (by simp [arm])
    obtain ⟨inside, expected, target, fits⟩ := arrives
    refine ⟨r, rfl, ?_, inside, expected, target, law.widen fits next, good⟩
    have ran := transaction_dispatch (p := p) (cfg := cfg) (w := w) (policy := policy) ins
    cases result : Core.Reference.Scheduler.active p cfg policy a w <;> simp [result, got, Except.toOption] at ran
    rw [ran]

/-- A valid running activation at a submit site has zero prior applications.
This excludes submitting after an unacknowledged delivery. The proof considers
the possible next input that delivers the operation. -/
theorem submit_requires_zero {a : Activation} {id : Nat}
    (typed : Core.Typing.WellTyped p entry notes) (member : a.frame.proc ∈ p.procs)
    (ins : a.frame.proc.code[a.frame.pc]? = some (.step (.protocol (.transaction (.invoke .submit))) yes no))
    (valid : Valid (notes.grants.getD a.frame.proc.decl.name {}) id d a w) :
    w.protocols.2.2.applied = 0 := by
  obtain ⟨r, update, _, _, _, _, _, world⟩ :=
    transaction_progress typed member ins {deliver := true} {} valid
  unfold reply at update
  obtain ⟨handle, _, sent⟩ := Option.bind_eq_some.mp update
  cases handle with
  | none => cases sent
  | some token =>
    cases sent
    have bound : w.protocols.2.2.applied + 1 ≤ 1 := world.2.2.1
    omega

/-- A path of consecutive transaction instructions using the reply rules.
The selected outcomes may revisit earlier sites. -/
inductive Segment (cfg : RunOptions) : Activation → World → Nat → Activation → World → Prop where
  | empty : Segment cfg a w 0 a w
  | next (site : a.frame.proc.code[a.frame.pc]? = some (.step (.protocol (.transaction op)) yes no))
      (update : reply cfg op a w = some r)
      (rest : Segment cfg (r.resume a yes no) (r.update w) n b v) :
      Segment cfg a w (n + 1) b v

/-- The independent rules and the Reference scheduler reach the same valid
state at the end of a transaction segment. The length is limited by the
supplied schedule or by reaching the next instruction of another kind. -/
theorem transaction_prefix {a : Activation} {id : Nat}
    (typed : Core.Typing.WellTyped p entry notes) (member : a.frame.proc ∈ p.procs)
    (valid : Valid (notes.grants.getD a.frame.proc.decl.name {}) id d a w)
    (cfg : RunOptions) (policy : Core.RunPolicy) (ticks : List Nat) :
    ∃ consumed remaining b v, ticks = consumed ++ remaining ∧
      Segment cfg a w consumed.length b v ∧
      Core.Reference.Interleaving.Schedule.run p cfg policy (.active a) w consumed = .ok (.active b, v) ∧
      Valid (notes.grants.getD b.frame.proc.decl.name {}) id d b v ∧
      (remaining = [] ∨ ∀ op yes no, b.frame.proc.code[b.frame.pc]? ≠ some (.step (.protocol (.transaction op)) yes no)) := by
  induction ticks generalizing a w with
  | nil => exact ⟨[], [], a, w, rfl, .empty, rfl, valid, .inl rfl⟩
  | cons t ts ih =>
    by_cases here : ∃ op yes no, a.frame.proc.code[a.frame.pc]? = some (.step (.protocol (.transaction op)) yes no)
    · obtain ⟨op, yes, no, site⟩ := here
      obtain ⟨r, update, act, keep⟩ := transaction_progress typed member site cfg policy valid
      obtain ⟨done, left, b, v, split, path, ran, fit, stop⟩ :=
        ih (a := r.resume a yes no) member keep
      refine ⟨t :: done, left, b, v, congrArg (List.cons t) split,
        .next site update path, ?_, fit, stop⟩
      simpa [Core.Reference.Interleaving.Schedule.run, Core.Reference.Scheduler.step,
        Core.Reference.Scheduler.visit, act, bind, Except.bind] using ran
    · exact ⟨[], _, a, w, rfl, .empty, rfl, valid, .inr (fun _ _ _ h => here ⟨_, _, _, h⟩)⟩


private theorem entry_grants (entry : Compiler.Service.entry p = .ok (q, g)) :
    p.findProc? "main" = some q ∧ q.decl.capabilities.entry.model = g.entry ∧ g.slots = 0 := by
  unfold Compiler.Service.entry at entry
  obtain ⟨root, lookup, rest⟩ := Core.Result.bind_ok entry
  unfold Core.Reference.Machine.findProc at lookup
  split at lookup <;> rename_i found <;> cases lookup
  dsimp only at rest
  split at rest <;> try contradiction
  split at rest <;> try contradiction
  split at rest <;> try contradiction
  rename_i fresh
  simp only [pure_bind] at rest
  obtain ⟨_, _, done⟩ := Core.Result.bind_ok rest
  cases done
  exact ⟨found, eq_of_beq fresh, rfl⟩

/-- Service entry supplies the initial representation used by
`transaction_prefix`. The parameters are the data slots and memory
passed to `Scheduler.execute`; the interpreter initializes the protocol
stores and selects the transaction identity 17. -/
theorem initial_valid (typed : Core.Typing.WellTyped p "main" notes)
    (enabled : Core.Typing.protocols p) (entry : Compiler.Service.entry p = .ok (q, g))
    (args : Core.Reference.Slots) (memory : Core.Reference.Memory) :
    let boot := Core.Reference.Scheduler.privateBanks {protocols := g.shared, memory}
      (System.initial args.size).toArray q.decl.locals.length
    let a := {frame := Core.Reference.Machine.frame q args, held := g.initial 17, banks := boot.1 : Activation}
    q ∈ p.procs ∧ Valid (notes.grants.getD q.decl.name {}) 17 g.territory a boot.2 := by
  obtain ⟨found, fresh, empty⟩ := entry_grants entry
  obtain ⟨member, _, bound, _⟩ := Core.Typing.reachable_typed typed (.enter found)
  obtain ⟨_, t, atPC, fits⟩ := (typed.grants enabled q member).2.1 bound
  rw [fresh] at fits
  refine ⟨member, bound, t, atPC, ?_, Model.Scheduler.validWorld g 17⟩
  have held := (Standard.laws 1 Standard.ticket 17).widen fits (Model.Scheduler.initialized g 17)
  obtain ⟨slots, ends, pub, txn⟩ := g
  cases empty
  exact held

end ViveProofs.Protocols.Reference

