-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Iteration.Slots
import Vive.Core.Reference.Library.WordMap.Iteration.Next
import Vive.Core.Reference.Library.Adapter.Partition

/-! Certify each one-call lifecycle operation using its physical input,
    output and memory terms. The next-step summary crosses the actual
    sparse scan, and the drain uses it through its ordinary wrapper. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Iteration

namespace Inspect
open Adapter

variable {s : Bool} {t : Task}

private def next (c : Next.Kernel proc) (k : Kind) :
    Summary (env (.next k) (s := s)) p (entry (env (.next k)) proc (input (.next .into))) 0 :=
  ⟨s,out s (.next .into),0,⟨9,3⟩,false,fun x => by
    simp only [entry,inputs,outputs]
    have run := c.yields (p := p) (policy := x.policy) (m := x.mem) x.valid
    rw [Next.cost,Nat.add_comm,x.has] at run
    exact run,by intro h; contradiction⟩

private def worker? [DecidableEq Instr] (p : Checked) (s : Bool) :
    (t : Task) → Summarize (env t (s := s)) p
  | .next k => fun proc f m => do
    if h : f = input (.next .into) then
      if j : m = 0 then return j ▸ h ▸ next (← Next.kernel? proc).down k
    none
  | _ => fun _ _ _ => none

private theorem empty (x : Sample s) : IR.Cmp.eq.eval x.cur.len.toUInt64 0 = !s := by
  have fit : x.cur.len < 2^64 := Nat.lt_of_le_of_lt x.cur.table.len_le x.valid.layout.fits
  apply Bool.eq_iff_iff.mpr
  simp [IR.Cmp.eval,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' fit,x.empty]

private def indexed (f : Frame) (i : Nat) (t : Task) (s : Bool) :
    Option (PLift (∀ x : Sample s, readIndexed ((env t x).slots f) i = .ok (x.cur.len,x.cur.table.buckets))) :=
  if h : f.object? i = some (.atom false) ∨ f.object? i = some (.ref (.atom false)) then
    some ⟨fun x => by rcases h with hit | hit <;> rw [readIndexed,(env t x).held hit] <;> rfl⟩ else none

private theorem end_ {f : Frame} (x : Sample s) (live : f.object? i = some (.atom false)) :
    runOp x.policy ((env t x).slots f) x.mem (.releaseEmpty i) =
      .ok ⟨!s,(env t x).slots (if s then f else f.set! i .vacant),(env t x).memory (if s then 0 else 1)⟩ := by
  have has : liveAt ((env t x).slots f) i = .ok x.cur.table.storage := (env t x).held live
  cases s
  · rw [Table.release_empty has (x.empty.mpr rfl)]
    simp only [Bool.false_eq_true,↓reduceIte,Env.put]; rfl
  · have cnt : x.cur.table.len ≠ 0 := fun e => Bool.noConfusion (x.empty.mp e)
    simp [runOp,has,Table.storage,cnt,bind,Except.bind,pure,Except.pure]; rfl

private def primitive (t : Task) (s : Bool) (op : Op) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (env t (s := s)) op f m) := match op with
  | .slen dst i => do
    let h ← indexed f i t s
    return ⟨true,f.set! dst (reg .len),m,fun x => by
      simp only [runOp,Env.put,h.down x,bind,Except.bind,pure,Except.pure]; rfl⟩
  | .scap dst i => do
    let h ← indexed f i t s
    return ⟨true,f.set! dst (reg .width),m,fun x => by
      simp only [runOp,Env.put,h.down x,bind,Except.bind,pure,Except.pure,Table.buckets_size]; rfl⟩
  | .releaseEmpty i =>
    if h : f.object? i = some (.atom false) ∧ m = 0 then
      some ⟨!s,if s then f else f.set! i .vacant,if s then 0 else 1,fun x => by rw [h.2]; exact end_ x h.1⟩
    else none
  | op => structured? (values t) op f m

abbrev Readers (t : Task) (p : Checked) := (s : Bool) → Reader (env t (s := s)) p

def reader [DecidableEq Instr] (p : Checked) (t : Task) : Readers t p := fun s => {
  worker := worker? p s t
  compare f a b := match f,a,b with
    | .eq,.ref .len,.lit n => if h : n = 0 then some ⟨!s,fun x => by subst n; exact empty x⟩ else none
    | _,_,_ => none
  calculate f a b := match f,a,b with
    | .sub,.ref .width,.lit n => if h : n = 1 then some ⟨.ref .mask,fun _ => by subst n; rfl⟩ else none
    | _,_,_ => none
  primitive := primitive t s }

private def Correct (p : Checked) (proc : CheckedProc) (t : Task) (s : Bool) (n fuel : Nat) :=
  ∀ d : Sample s, t.units d.cur = n → Returns p d.policy fuel (Machine.frame proc (t.args d.cur)) d.mem
    (t.ok d.cur.head.isSome) (t.output d.cur) (t.final d.cur d.mem)

private def validate (readers : Readers t p) (proc : CheckedProc) (s : Bool) : Option (Plan (Correct p proc t s)) := do
  let proof ← (readers s).check proc (input t) (out s t) (t.ok s) (final := final s t)
  return ⟨proof.cost,fun _ _ budget x h => by
    rw [←h] at budget
    have run := (proof.executes x).extend budget
    rw [entry,inputs,outputs,memory] at run
    rw [x.has]
    exact run⟩

def check (readers : Readers t p) (proc : CheckedProc) : Option (CheckedEffect p proc t) := do
  let plan ← Plan.partition [false,true] (fun i => by cases i <;> decide) (validate readers proc)
  return ⟨plan.cost,fun c ready policy m =>
    plan.proves _ _ (Nat.le_refl _) _ (Sample.of c ready policy m) rfl⟩

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (t : Task) := check (reader p t) proc

end Inspect

end Iteration

end Vive.Core.Reference.Library.WordMap
