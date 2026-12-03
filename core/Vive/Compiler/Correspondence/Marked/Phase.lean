-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Cursor
import Vive.Compiler.Correspondence.Marked.Snapshot
import Vive.Compiler.Correspondence.Marked.Vacant

/-!
# Re-entering the same program point with new lexical values

A phase stops at a request or return, or it reaches a loop head with
a checked assignment to each live source binding. The latter outcome
keeps the remaining machine history at the same memory and host state
as the actual re-entry. A counted phase advances the index by one. A phase
with a reply on each backedge carries verified range limits.
-/
namespace Vive.Compiler.Correspondence.Marked
open Core Reference

inductive Progress where
  | counted (cursor : Cursor) (initial : Bool)
  | guarded (limits : Snapshot)

structure Header where
  pc : Nat
  empty : List Nat
  progress : Progress

def Header.counted (pc : Nat) (empty : List Nat) (cursor : Cursor) (initial : Bool) : Header :=
  ⟨pc,empty,.counted cursor initial⟩

def Header.recurrent (pc : Nat) (limits : Snapshot) : Header := ⟨pc,[],.guarded limits⟩

def Header.Transfer (head : Header) (before after : Slots) : Prop :=
  match head.progress with
  | .guarded cs => cs.meet after
  | .counted c init => c.Transfer init before after

def Header.tested (head : Header) (regs : Registers) (facts : Facts) :=
  match head.progress with
  | .guarded cs => cs.checked regs facts
  | .counted c init => c.tested init regs facts

private theorem Header.transfer (head : Header) (ok : head.tested regs facts) (known : Holds env facts)
    (agree : Agrees env regs slots) : head.Transfer env.initial slots := by
  unfold Header.tested at ok
  unfold Header.Transfer
  cases pos : head.progress with
  | guarded cs =>
    simp only [pos] at ok
    exact Snapshot.sound ok agree known
  | counted c init =>
    simp only [pos] at ok
    exact c.transfer ok known agree

private theorem Arrives.ofReduce (known : Holds env facts) (seen : Arrives env values (plan.reduce facts) calls) :
    Arrives env values plan calls := by
  induction plan with
  | free | enter | unsupported | again | returns | call => exact seen
  | test t k ih =>
    cases hit : t.known facts with
    | none => simpa [Protocol.reduce,hit] using seen
    | some b => exact .test (Test.known_sound known hit) (ih b (by simpa [Protocol.reduce,hit] using seen))

/-- The consumed prefix reaches the continuation with the named
bindings. The residual observation starts from its checked state. -/
def Reenters (head : Header) (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (q : CheckedProc)
    (env : Tape) (point : Observation) (mem : Memory) (host : σ) (plan : Protocol) (calls : List Exchange) :=
  ∃ before tail values slots m h, calls = before ++ tail ∧ Arrives env values plan before ∧
    head.Transfer env.initial slots ∧ Fits env values slots ∧ slots.size = q.decl.slots.length ∧
    EmptyAt slots head.empty ∧ Observes p policy oracle q head.pc slots m h tail point mem host

def Passes (head? : Option Header) (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (q : CheckedProc)
    (env : Tape) (point : Observation) (mem : Memory) (host : σ) (plan : Protocol) (calls : List Exchange) :=
  Allows env point plan calls ∨ ∃ head ∈ head?, Reenters head p policy oracle q env point mem host plan calls

theorem Passes.ofReduce (known : Holds env facts)
    (seen : Passes head? p policy oracle q env point mem host (plan.reduce facts) calls) :
    Passes head? p policy oracle q env point mem host plan calls := by
  rcases seen with end_ | ⟨head,at_,before,tail,values,slots,m,h,eq,hit,after⟩
  · exact .inl (end_.ofReduce known)
  · exact .inr ⟨head,at_,before,tail,values,slots,m,h,eq,hit.ofReduce known,after⟩

theorem Passes.call (target : r.name = name) (given : Fits env args r.args)
    (rest : Passes head? p policy oracle q env point mem host (next r.ok) tail) :
    Passes head? p policy oracle q env point mem host (.call name args next) (r :: tail) := by
  rcases rest with end_ | ⟨head,at_,before,tail,values,slots,m,h,eq,hit,after⟩
  · exact .inl (.call target given end_)
  · exact .inr ⟨head,at_,r :: before,tail,values,slots,m,h,congrArg (r :: ·) eq,
      .call target given hit,after⟩

def Header.prepared (head : Header) (regs : Registers) (values : List Binding) (facts : Facts) (width : Nat) :=
  head.tested regs facts && binds regs values && regs.size == width &&
    head.empty.all (fun slot => decide (regs[slot]! = Atom.vacant))

theorem Header.ready (head : Header) (prepared : head.prepared regs values facts q.decl.slots.length)
    (known : Holds env facts) (agree : Agrees env regs slots) (run : Observes p policy oracle q head.pc slots m h calls point mem host) :
    Reenters head p policy oracle q env point mem host (.again values) calls := by
  simp only [Header.prepared,Bool.and_eq_true, Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,beq_iff_eq] at prepared
  obtain ⟨⟨⟨replies,vals⟩,size⟩,vacant⟩ := prepared
  refine ⟨[],calls,values,slots,m,h,rfl,.here,?_,agree.fits vals,agree.size.symm.trans size,?_,run⟩
  · exact head.transfer replies known agree
  · intro i inside
    have := of_decide_eq_true (List.all_eq_true.mp vacant i inside)
    rw [← agree.value,this]
    rfl

end Vive.Compiler.Correspondence.Marked
