-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Equality
import ViveProofs.Ownership.Termination.WordTurns

/-!
# Abstract transitions for a guarded counter

A comparison contributes a lower or upper bound on the
compared register. Checking both outgoing edges lets the
validator discover a guard anywhere on a cycle. Arithmetic
updates carry their wrapping value until the abstract state
establishes a sufficient non-wrapping bound.
-/
namespace ViveProofs.Ownership.Termination
open Vive.Core Reference

namespace WordBounds

def lo : Arg → Nat | .lit x => x.toNat | _ => 0
def hi : Arg → Nat | .lit x => x.toNat | _ => width-1

private theorem span (h : readArg s a = .ok w) : lo a ≤ w.toNat ∧ w.toNat ≤ hi a := by
  cases a
  · cases Except.ok.inj h
    exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  · have := UInt64.toNat_lt w
    simp only [lo,hi,width]
    omega

def restrict (cmp : IR.Cmp) (a : Arg) (branch : Bool) : Update :=
  match cmp,branch with
  | .lt,true => .test 0 (hi a - 1)
  | .lt,false => .test (lo a) width
  | .le,true => .test 0 (hi a)
  | .le,false => .test (lo a + 1) width
  | .eq,true => .test (lo a) (hi a)
  | .eq,false => .test (if hi a = 0 then 1 else 0) width

theorem restricted (cmp : IR.Cmp) (h : readArg s a = .ok w) (r : UInt64) :
    (restrict cmp a (cmp.eval r w)).permits r.toNat r.toNat := by
  obtain ⟨lb,ub⟩ := span h
  have n : r.toNat < width := UInt64.toNat_lt r
  cases cmp
  · by_cases e : r = w
    · simp [e,IR.Cmp.eval,restrict,Update.permits,lb,ub]
    · have diff : r.toNat ≠ w.toNat := fun eq => e (UInt64.toNat_inj.mp eq)
      have b : (r == w) = false := by simp [e]
      simp only [IR.Cmp.eval,b,restrict,Update.permits,true_and]
      split <;> omega
  · by_cases e : r < w <;> simp [IR.Cmp.eval,e,restrict,Update.permits] <;> rw [UInt64.lt_iff_toNat_lt] at e <;> omega
  · by_cases e : r ≤ w <;> simp [IR.Cmp.eval,e,restrict,Update.permits] <;> rw [UInt64.le_iff_toNat_le] at e <;> omega

inductive Action where
  | compare (cmp : IR.Cmp) (arg : Arg)
  | add (stride : UInt64)
  | sub (stride : UInt64)
  | twice
  | floor (v : UInt64)

def Action.op (i : Nat) : Action → Op
  | .compare cmp b => .cmp cmp (.reg i) b
  | .add d => .bin .add i (.reg i) (.lit d)
  | .sub d => .bin .sub i (.reg i) (.lit d)
  | .twice => .bin .add i (.reg i) (.reg i)
  | .floor v => floorOp i v

def Action.edges (y n : Nat) : Action → List (Nat × Update)
  | .compare cmp b => [(y,restrict cmp b true),(n,restrict cmp b false)]
  | .add d => [(y,.add d.toNat)]
  | .sub d => [(y,.sub d.toNat)]
  | .twice => [(y,.twice)]
  | .floor v => [(y,.floor v.toNat)]

theorem Action.valid (act : Action) (site : q.code[pc]? = some (.step (act.op slot) y n)) (step : Turn g q pc s dst t) :
    ∃ u, (dst,u) ∈ act.edges y n ∧ u.permits (get slot s) (get slot t) := by
  cases act with
  | compare cmp arg =>
    obtain ⟨r,b,h,k,rfl,rfl⟩ := compared step site
    have within := restricted cmp k r
    rw [←(read h).2] at within
    exact ⟨_,by cases cmp.eval r b <;> simp [edges],within⟩
  | add d =>
    obtain ⟨r,b,h,k,rfl,sum⟩ := updated step site
    cases Except.ok.inj k
    refine ⟨.add d.toNat,by simp [edges],?_⟩
    rw [sum,(read h).2]
    exact UInt64.toNat_add r d
  | sub d =>
    obtain ⟨r,b,h,k,rfl,sub⟩ := updated step site
    cases Except.ok.inj k
    refine ⟨.sub d.toNat,by simp [edges],?_⟩
    rw [sub,(read h).2]
    exact fun le => UInt64.toNat_sub_of_le r d (UInt64.le_iff_toNat_le.mpr le)
  | twice =>
    obtain ⟨r,b,h,k,rfl,sum⟩ := updated step site
    cases Except.ok.inj (h.symm.trans k)
    refine ⟨.twice,by simp [edges],?_⟩
    rw [sum,(read h).2]
    exact UInt64.toNat_add r r
  | floor v =>
    obtain ⟨rfl,eq⟩ := raised step site
    exact ⟨.floor v.toNat,by simp [edges],eq⟩

structure Flow (g : Checked) (q : CheckedProc) (slot pc : Nat) where
  options : List (Nat × Update)
  valid : ∀ {dst s t}, Turn g q pc s dst t → ∃ u, (dst,u) ∈ options ∧ u.permits (get slot s) (get slot t)

def other (q : CheckedProc) (slot pc : Nat) : Flow g q slot pc :=
  let u := if keeps q pc slot then Update.same else .lost
  ⟨(edges q pc).map (·,u),by
    intro dst s t step
    refine ⟨u,List.mem_map.mpr ⟨_,step.present,rfl⟩,?_⟩
    unfold u
    split
    next ok => exact congrArg number (step.sameSlot ok)
    next => trivial⟩

def Action.suggest : Op → Option Action
  | .cmp cmp _ b => some (.compare cmp b)
  | .bin .add _ _ (.lit d) => some (.add d)
  | .bin .sub _ _ (.lit d) => some (.sub d)
  | .bin .add .. => some .twice
  | .select .lt _ _ (.lit c) .. => some (.floor c)
  | _ => none

def flow (q : CheckedProc) (i pc : Nat) : Flow g q i pc :=
  match site : (q.code[pc]? : Option Instr) with
  | some (.step op y n) =>
    if let some action := Action.suggest op then
      if same : action.op i = op then
        ⟨action.edges y n,fun step => action.valid (by rwa [same]) step⟩
      else other q i pc
    else other q i pc
  | _ => other q i pc

end WordBounds

end ViveProofs.Ownership.Termination
