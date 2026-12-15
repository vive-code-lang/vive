-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Repeated.Paths
import Vive.Core.Reference.Library.TaskGroup.Workers.Agreement

/-! A selected repeated task terminates within an affine
    fuel bound, gives exactly the iterated scalar, and
    preserves memory. Its result identifies every matching
    standalone callback in a scheduled group. -/
namespace Vive.Core.Reference.Library.TaskGroup.Repeated

open Adapter (Leads)
open Lane (workArgs worked)
variable (s : Plan p q) {policy : RunPolicy} {m : Memory}

def Plan.answer (s : Plan p q) (x n : UInt64) := iterate s.step x n.toNat
def Plan.iterations (s : Plan p q) (n : Nat) := s.next.cost.fixed*n+s.last.cost.fixed
def Plan.cost (s : Plan p q) : Nat → Nat
  | 0 => s.empty.cost.fixed
  | n+1 => s.enter.cost.fixed+s.iterations n

private def at_ (s : Plan p q) (x i : UInt64) (n : Nat) (saved : Slots) : Machine.Frame :=
  ⟨q,s.layout.pc,s.layout.inst x n.toUInt64 i (i+n.toUInt64) saved⟩

private theorem output_val (d : Case phase) (val : Num) :
    (env d).slots (output val) = worked true (.word (apply val d.x d.n d.i)) := by cases val <;> rfl

private theorem nonzero (h : n+1 < 2^64) : ((n+1).toUInt64 == 0) = false := by
  simp [←UInt64.toNat_inj]; omega

private theorem pred_ (n : Nat) : (n+1).toUInt64-1 = n.toUInt64 := by
  simp [Nat.toUInt64,UInt64.ofNat_add]

private theorem lead (h : n+1 < 2^64) (x : UInt64) :
    ∃ saved, Leads p policy s.enter.cost.fixed (Machine.frame q (workArgs (job x (n+1).toUInt64))) m
      (at_ s x 0 (n+1) saved) m := by
  let d : Case .start := ⟨x,(n+1).toUInt64,0,by simp,nonzero h,policy,m,#[]⟩
  obtain ⟨saved,path⟩ := s.enter.reaches d
  rw [Layout.interpret] at path
  simp only [at_,UInt64.zero_add]
  exact ⟨saved,path⟩

private theorem more {i : UInt64} (h : i.toNat+n+2 < 2^64) (x : UInt64) (saved : Slots) :
    ∃ next, Leads p policy s.next.cost.fixed (at_ s x i (n+2) saved) m
      (at_ s (apply s.step x (n+2).toUInt64 i) (i+1) (n+1) next) m := by
  have rem_ : allowed .more (n+2).toUInt64 := by
    change ((n+2).toUInt64-1 == 0) = false
    rw [pred_ (n+1)]
    exact nonzero (by omega)
  have later : i+1 < i+(n+2).toUInt64 := by
    change (i+1).toNat < (i+(n+2).toUInt64).toNat
    simp [UInt64.toNat_add]
    omega
  let d : Case .more := ⟨x,(n+2).toUInt64,i,fun _ => decide_eq_true later,rem_,policy,m,saved⟩
  obtain ⟨next,path⟩ := s.next.reaches d
  simp only [Layout.here,Adapter.site,Layout.present,Layout.interpret] at path
  rw [show apply previous d.x d.n d.i = (n+1).toUInt64 from pred_ (n+1)] at path
  have same : i+1+(n+1).toUInt64 = i+(n+2).toUInt64 := by
    rw [UInt64.add_assoc,UInt64.add_comm 1]
    simp [Nat.toUInt64,UInt64.ofNat_add,UInt64.add_assoc]
  simp only [at_,same]
  exact ⟨next,path⟩

private theorem last (x i : UInt64) (saved : Slots) :
    Returns p policy s.last.cost.fixed (at_ s x i 1 saved) m true (worked true (.word (apply s.step x 1 i))) m := by
  let d : Case .finish := ⟨x,1,i,fun _ => decide_eq_false (by simp),rfl,policy,m,saved⟩
  have path := s.last.runs d
  simp only [Layout.here,Adapter.site,Layout.present,output_val] at path
  exact path

private theorem loop {i : UInt64} (h : i.toNat+n+1 < 2^64) (x : UInt64) (saved : Slots) :
    Returns p policy (s.iterations n) (at_ s x i (n+1) saved) m true
      (worked true (.word (visit s.step x i (n+1)))) m := by
  induction n generalizing saved x i with
  | zero =>
    simp only [Plan.iterations,Nat.mul_zero,Nat.zero_add]
    exact last s x i saved
  | succ n ih =>
    obtain ⟨next,reach⟩ := more s h x saved
    rw [show s.iterations (n+1) = s.next.cost.fixed+s.iterations n by simp [Plan.iterations,Nat.mul_succ]; omega]
    exact reach (ih (i := i+1) (by simp [UInt64.toNat_add]; omega) _ next)

private theorem run (h : n < 2^64) (x : UInt64) :
    Returns p policy (s.cost n) (Machine.frame q (workArgs (job x n.toUInt64))) m true
      (worked true (.word (iterate s.step x n))) m := by
  cases n with
  | zero => exact s.empty.runs ⟨x,0,0,by simp,rfl,policy,m,#[]⟩
  | succ n =>
    obtain ⟨saved,reach⟩ := lead s h x
    exact reach (loop s (i := 0) (by simpa using h) x saved)

theorem Plan.returns (x n : UInt64) :
    Returns p policy (s.cost n.toNat) (Machine.frame q (workArgs (job x n))) m true
      (worked true (.word (s.answer x n))) m := by
  have ok := run s (policy := policy) (m := m) (UInt64.toNat_lt n) x
  rwa [show n.toNat.toUInt64 = n from UInt64.ofNat_toNat] at ok

theorem Plan.callback {f : Dialogue.Method p dst} (c : Plan p f.proc)
    (ran : Lane.computes f policy (job x n) m tag val mem_) :
    tag = true ∧ val = .word (c.answer x n) ∧ mem_ = m :=
  Workers.computed ran ⟨_,c.returns x n⟩

end Vive.Core.Reference.Library.TaskGroup.Repeated
