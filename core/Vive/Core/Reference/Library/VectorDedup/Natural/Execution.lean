-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorDedup.Natural.Prefix
import Vive.Core.Reference.Library.VectorDedup.Natural.Runs

/-! Charge each later candidate once across the transition from search to compaction. -/
namespace Vive.Core.Reference.Library.VectorDedup.Natural
open Machine

namespace Prefix

def Via (p : Checked) (q : CheckedProc) (i : Input) (pol : RunPolicy) (limit : Nat)
    (f : Frame) (m : Memory) (out : Slots) (mem : Memory) :=
  ∃ (pos : Option Nat) (n k : Nat),
    Returns p pol n f m pos.isSome (i.reply pos) m ∧
    Returns p pol k (i.resume q pos) m true out mem ∧ n+k ≤ limit

theorem walk (g : Certificate p q) (i : Input) (h : Walk g.cmp pol input m output e ticks) :
    ∀ (side : Bool) (flag prior : Option Value) (kept : List Value) (x : Value) (xs : List Value),
      input = x::xs → i.items = kept ++ input →
      Via p q i pol (ticks+12*xs.length+12) ⟨g.seek.proc,pc side,entry i kept.length flag prior⟩
        m (slots i.cap (kept ++ output)) e := by
  induction h with
  | empty => intro _ _ _ _ _ _ eq;cases eq
  | last =>
    intro side flag prior kept _ _ eq present;cases eq
    rw [←present]
    obtain ⟨fit,cell⟩ := i.next present
    exact ⟨none,2,2,exhausted g i side flag prior fit cell,Resume.unique g i,by omega⟩
  | @distinct m x y n xs ys e k r rest ih =>
    intro side flag prior kept _ _ eq present;cases eq
    have next := ih (!side) (word 0) (word kept.length.toUInt64) (kept++[x]) y xs rfl (by simp [List.append_assoc,present])
    simp only [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append] at next
    obtain ⟨pos,first,last,scan,done_,limit⟩ := next
    have pass := compare g i side flag prior present r (different g i side kept.length scan)
    exact ⟨pos,_,last,pass,done_,by simp only [List.length_cons];omega⟩
  | @same m x y n xs ys e k r rest _ =>
    intro side flag prior kept _ _ eq present;cases eq
    have found := compare g i side flag prior present r (matched g i side kept.length)
    let l := i.layout kept
    have tail_ := Compact.walk g l rest false none kept.toArray 1 x xs rfl
    have done_ := Resume.duplicate g i kept present tail_
    exact ⟨some kept.length,_,_,found,done_,by simp only [List.length_cons];omega⟩

end Prefix

/-- The prefix and compaction never compare the same candidate twice. -/
theorem Certificate.executes (g : Certificate p q) (cap : Nat) (fit : xs.length < UInt64.size)
    (h : Walk g.cmp pol xs m ys e ticks) :
    Returns p pol (ticks+12*xs.length+7) (frame q (slots cap xs)) m true (slots cap ys) e := by
  let i : Input := ⟨cap,xs,fit⟩
  have reached : Prefix.Via p q i pol (ticks+12*xs.length+5) (frame g.seek.proc i.reply) m (slots cap ys) e := by
    cases xs with
    | nil =>
      cases h
      exact ⟨none,3,2,Prefix.start g i (Prefix.exhausted (j:=0) g i false none none (by decide) rfl),Resume.unique g i,by decide⟩
    | cons x xs =>
      obtain ⟨pos,n,k,scan,tail_,limit⟩ := Prefix.walk g i h false none none [] x xs rfl rfl
      have start_ := Prefix.start g i scan
      exact ⟨pos,_,k,start_,tail_,by simp only [List.length_cons];omega⟩
  obtain ⟨pos,n,k,scan,tail_,bound⟩ := reached
  let s := i.start none false
  let t := i.start none true
  have loan : runOp pol s m (.borrow 6 0 {}) = .ok ⟨true,t,m⟩ := rfl
  have called := g.seek.call (s:=t) (g.body.site 1) rfl scan (Nat.le_refl 2) rfl tail_
  rw [frame,entry_vacant_locals g.body.vacant]
  exact (called.before (step (g.body.site 0) loan)).extend (by omega)

/-- One comparison per later candidate, even across the change of pass. -/
inductive Charges (price : α → Nat → Prop) : List α → Nat → Prop
  | nil : Charges price [] 0
  | cons : price x n → Charges price xs k → Charges price (x::xs) (n+k)

theorem Charges.fixed (h : Charges (fun x n => n = price x) xs ticks) :
    ticks = (xs.map price).sum := by
  induction h with
  | nil => rfl
  | cons one _ rest => rw [one,rest,List.map_cons,List.sum_cons]

variable {cmp : Compare p} {repr : α → Value} {same : α → α → Bool}
  {valid : α → Prop} {price : α → Nat → Prop}

def Reads (cmp : Compare p) (pol : RunPolicy) (repr : α → Value) (same : α → α → Bool)
    (valid : α → Prop) (price : α → Nat → Prop) :=
  ∀ m x y, valid x → valid y → ∃ n, Compares cmp pol m (repr x) (repr y) (same x y) n ∧ price y n

private theorem more (r : Reads cmp pol repr same valid price) (m : Memory)
    (h : valid x) (ok : ∀ y ∈ xs, valid y) :
    ∃ n, Walk cmp pol ((x::xs).map repr) m ((fold same x xs).kept.map repr)
      (settle repr m (fold same x xs).released) n ∧ Charges price xs n := by
  induction xs generalizing x m with
  | nil => exact ⟨0,.last,.nil⟩
  | cons y ys ih =>
    have hy := ok y List.mem_cons_self
    have tail_ := fun z hz => ok z (List.mem_cons_of_mem _ hz)
    obtain ⟨_,c,one⟩ := r m x y h hy
    rw [fold]
    cases agree : same x y with
    | false =>
      rw [agree] at c
      obtain ⟨_,rest,cost⟩ := ih m hy tail_
      exact ⟨_,.distinct c rest,.cons one cost⟩
    | true =>
      rw [agree] at c
      obtain ⟨_,rest,cost⟩ := ih (release (repr y) m) h tail_
      exact ⟨_,.same c rest,.cons one cost⟩

theorem Reads.walk (r : Reads cmp pol repr same valid price) (m : Memory)
    (ok : ∀ y ∈ xs, valid y) :
    ∃ n, Walk cmp pol (xs.map repr) m ((runs same xs).kept.map repr)
      (settle repr m (runs same xs).released) n ∧ Charges price xs.tail n := by
  cases xs with
  | nil => exact ⟨0,.empty,.nil⟩
  | cons x xs => exact more r m (ok x List.mem_cons_self) (fun z hz => ok z (List.mem_cons_of_mem _ hz))

end Vive.Core.Reference.Library.VectorDedup.Natural
