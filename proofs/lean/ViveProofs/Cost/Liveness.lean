-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.LoanLiveness
import ViveProofs.Cost.Backward
import ViveProofs.Cost.BitClosure

/-! Demand for a loan follows a surviving slot backwards over a
    feasible exit, or follows a parent link at the same instruction.
    Characterize the result of the production lifetime analysis by
    finite derivations of these two rules from local reads. -/
namespace ViveProofs.Cost.Liveness

open Vive.Core Check.LoanLiveness
open Vive.Analysis (Links)
open Vive.Analysis.BitClosure (close)
open Bits (Subset Inside)
open Backward (Visit)

/-- Inputs to the backward phase, after restricting the links and
    instruction masks to the tracked slots. -/
structure Problem where
  can : Op → Bool
  code : Array Instr
  info : Array Uses
  parents : Links

def Problem.reads (g : Problem) (pc : Nat) := g.code[pc]!.successors
def Problem.demand (g : Problem) (pc : Nat) (a : Array Nat) := demands g.can g.code[pc]! g.info[pc]! a
def Problem.step (g : Problem) := transfer g.can g.code g.info g.parents
def Problem.live (g : Problem) := liveBefore g.can g.code g.info g.parents

def Feasible (can : Op → Bool) := ∀ op, can op → op.canTakeFailure

theorem feasible (quiet) : Feasible (canRefuse quiet) := by
  intro op
  unfold canRefuse
  split
  · intro _; rfl
  · exact id

def Targets (code : Array Instr) := ∀ pc < code.size, ∀ dst ∈ code[pc]!.successors, dst < code.size

structure Ready (g : Problem) (slots : Nat) : Prop where
  edges : Targets g.code
  widths : g.info.size = g.code.size
  roots : ∀ i < g.code.size, Inside slots g.info[i]!.read
  targets : BitClosure.Targets slots g.parents
  refusal : Feasible g.can

/-- The exit can be taken, and it preserves the previous value of
    this slot. A jump preserves every slot. -/
def carries (can : Op → Bool) (ins : Instr) (u : Uses) (dst slot : Nat) : Prop :=
  match ins with
  | .jump k => dst = k
  | .step op yes no => (dst = yes ∧ ¬u.yes.written.testBit slot) ∨
      (dst = no ∧ can op ∧ ¬u.no.written.testBit slot)
  | _ => False

theorem successor (allowed : Feasible can) (hit : carries can ins u dst slot) : dst ∈ ins.successors := by
  cases ins <;> simp [carries,Instr.successors,Instr.edges] at *
  · rcases hit with ⟨eq,_⟩|⟨eq,ok,_⟩
    · exact .inl eq
    exact .inr ⟨allowed _ ok,eq⟩
  · exact hit

theorem without_iff (bits killed i : Nat) :
    (without bits killed).testBit i ↔ bits.testBit i ∧ ¬killed.testBit i := by
  simp only [without,Nat.testBit_xor,Nat.testBit_and]
  cases bits.testBit i <;> cases killed.testBit i <;> simp

theorem demands_iff (can ins u a i) : (demands can ins u a).testBit i ↔
    u.read.testBit i ∨ ∃ dst, carries can ins u dst i ∧ a[dst]!.testBit i := by
  cases ins <;> simp [demands,carries,without_iff]
  rename_i op yes no
  cases can op <;> simp [without_iff,or_and_right,exists_or,and_assoc,and_comm]

variable {g : Problem} {slots pc i : Nat}

def Problem.carries (g : Problem) (pc dst slot : Nat) := Liveness.carries g.can g.code[pc]! g.info[pc]! dst slot

private theorem Ready.bound (ok : Ready g slots) (pc_ : pc < g.code.size)
    (a : Array Nat) (rows : ∀ j ∈ g.reads pc, Inside slots a[j]!) : Inside slots (g.demand pc a) := by
  intro i hit
  rcases (demands_iff ..).mp hit with local_ | ⟨dst,e,h⟩
  · exact ok.roots pc pc_ i local_
  exact rows dst (successor ok.refusal e) i h

theorem Ready.rules (ok : Ready g slots) : Backward.Rules g.code.size slots g.reads g.step := by
  refine ⟨ok.edges,fun pc hi a rows => BitClosure.inside (ok.bound hi a rows) ok.targets,?_⟩
  intro pc _ a b sub
  apply BitClosure.monotone
  intro i hit
  rw [demands_iff] at hit ⊢
  rcases hit with local_ | ⟨dst,e,h⟩
  · exact .inl local_
  exact .inr ⟨dst,e,sub dst (successor ok.refusal e) i h⟩

inductive Needed (g : Problem) : Nat → Nat → Prop where
  | read (here : site < g.code.size) (hit : g.info[site]!.read.testBit slot) : Needed g site slot
  | edge (here : site < g.code.size) (stay : g.carries site dst slot) (after : Needed g dst slot) :
      Needed g site slot
  | parent (before : Needed g site child) (link : slot ∈ g.parents.neighbors child) : Needed g site slot

private theorem Needed.site (h : Needed g pc i) : pc < g.code.size := by
  induction h <;> assumption

private def Sound (g : Problem) (a : Array Nat) : Prop :=
  a.size = g.code.size ∧ ∀ pc < g.code.size, ∀ i, a[pc]!.testBit i → Needed g pc i

private theorem Sound.transfer (h : Sound g a) (ok : Ready g slots) (here : pc < g.code.size)
    (hit : (g.step pc a).testBit i) : Needed g pc i := by
  have derived := BitClosure.close_iff.mp hit
  clear hit
  induction derived with
  | root e =>
    rcases (demands_iff ..).mp e with local_ | ⟨dst,stay,after⟩
    · exact .read here local_
    exact .edge here stay (h.2 _ (ok.edges pc here dst (successor ok.refusal stay)) _ after)
  | step _ link ih => exact .parent ih link

private theorem sound (ok : Ready g slots) : Sound g g.live := by
  obtain ⟨_,c⟩ := Backward.solved ok.rules
  apply c.preserves (p := Sound g)
  · refine ⟨by simp,fun pc hi => ?_⟩
    simp [getElem!_def,Array.getElem?_replicate,hi]
  intro pc hi a s
  refine ⟨by simp [s.1],fun j hj i hit => ?_⟩
  by_cases same : j = pc
  · subst j
    rw [Backward.put a pc _ (s.1.symm ▸ hi)] at hit
    exact s.transfer ok hi hit
  rw [Backward.other _ _ _ _ same] at hit
  exact s.2 j hj _ hit

theorem least (ok : Ready g slots) : Backward.Least g.code.size slots g.step g.live := Backward.fixed_point ok.rules

private theorem complete (ok : Ready g slots) (needed : Needed g pc i) : g.live[pc]!.testBit i := by
  have eq (pc : Nat) (h : pc < g.code.size) :
      g.live[pc]! = close g.parents (g.demand pc g.live) := (least ok).fixed pc h
  induction needed with
  | read here hit =>
    rw [eq _ here,BitClosure.close_iff]
    exact .root ((demands_iff ..).mpr (.inl hit))
  | edge here stay _ ih =>
    rw [eq _ here,BitClosure.close_iff]
    exact .root ((demands_iff ..).mpr (.inr ⟨_,stay,ih⟩))
  | parent before link ih =>
    rw [eq _ before.site,BitClosure.close_iff] at ih ⊢
    exact .step ih link

/-- A slot is live before an instruction exactly when a local read
    demands its value, possibly through preserved exits and parents. -/
theorem live_iff (ok : Ready g slots) (here : pc < g.code.size) : g.live[pc]!.testBit i ↔ Needed g pc i :=
  ⟨(sound ok).2 pc here i,complete ok⟩

def Problem.limit (g : Problem) (slots : Nat) := g.code.size + slots * Backward.edges g.code.size g.reads

theorem Problem.limit_le (g : Problem) (slots : Nat) : g.limit slots ≤ g.code.size + slots * (g.code.size * 2) := by
  have fanout (ins : Instr) : ins.successors.length ≤ 2 := by
    cases ins <;> simp [Instr.successors,Instr.edges]
    split <;> simp
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  simpa [Backward.edges,Problem.reads] using Worklist.total_le (n := g.code.size) (f := fun pc => (g.reads pc).length)
    (g := fun _ => 2) (fun pc _ => fanout g.code[pc]!)

/-- Slots visited by the parent traversal inside a single transfer. -/
def expanded (g : Problem) (slots : Nat) (v : Visit) :=
  (List.range slots).filter (g.step v.input v.state).testBit

def pops (g : Problem) (slots : Nat) (v : Visit) := (expanded g slots v).length
def tests (g : Problem) (slots : Nat) (v : Visit) := BitClosure.tests g.parents (expanded g slots v)

/-- Membership tests charge each parent link at each visited child. -/
structure Inner (g : Problem) (slots : Nat) (v : Visit) (ys : List Nat) : Prop where
  trace : let seed := g.demand v.input v.state
    BitClosure.Run g.parents ⟨seed,seed⟩ ys (g.step v.input v.state)
  exact_ : BitClosure.Census g.parents (g.demand v.input v.state) ys (g.step v.input v.state)
  length : ys.length = pops g slots v
  cost : BitClosure.tests g.parents ys = tests g slots v
  width : pops g slots v ≤ slots
  links : tests g slots v ≤ BitClosure.links g.parents

private theorem inner (ok : Ready g slots) (pc_ : v.input < g.code.size)
    (rows : Backward.Valid g.code.size slots v.state) : ∃ ys, Inner g slots v ys := by
  have roots := ok.bound pc_ v.state (fun j hj => rows.2 j (ok.edges v.input pc_ j hj))
  have valid := BitClosure.inside roots ok.targets
  obtain ⟨ys,run,c,len,width,links⟩ := BitClosure.measured roots ok.targets
  have p : ys.length = pops g slots v := by
    simpa [Bits.count,List.countP_eq_length_filter,pops,expanded,Problem.step,transfer,Problem.demand] using len
  have t : BitClosure.tests g.parents ys = tests g slots v := c.cost valid _
  exact ⟨ys,run,c,p,t,p ▸ width,t ▸ links⟩

structure Work (g : Problem) (slots : Nat) (xs : List Visit) : Prop where
  traversal : Backward.Certificate g.code.size slots g.reads g.step xs
  closure : ∀ v ∈ xs, ∃ ys, Inner g slots v ys
  transfers : xs.length ≤ g.limit slots
  expansions : Worklist.weight (pops g slots) xs ≤ g.limit slots * slots
  tests : Worklist.weight (tests g slots) xs ≤ g.limit slots * BitClosure.links g.parents

/-- Account for both nested loops in the production backward phase.
    The budgets count transfers, expanded slots and parent tests. -/
theorem measured (ok : Ready g slots) : ∃ xs, Work g slots xs := by
  obtain ⟨xs,c⟩ := Backward.solved ok.rules
  have time := c.bound.1
  have calls (v : Visit) (hv : v ∈ xs) : ∃ ys, Inner g slots v ys :=
    inner ok ((c.fronts v hv).ready _ List.mem_cons_self) (c.fronts v hv).valid
  refine ⟨xs,c,calls,time,?_,?_⟩
  · exact Nat.le_trans (Worklist.weight_le _ xs (fun v hv => (calls v hv).choose_spec.width)) (Nat.mul_le_mul_right _ time)
  · exact Nat.le_trans (Worklist.weight_le _ xs (fun v hv => (calls v hv).choose_spec.links)) (Nat.mul_le_mul_right _ time)

end ViveProofs.Cost.Liveness
