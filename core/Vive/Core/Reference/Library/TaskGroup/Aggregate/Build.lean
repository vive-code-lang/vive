-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Aggregate.Visit

/-! Construct the entire original buffer, handling both
    parts of the conditional replacement separately.
    The prior-signal path calls the selected request
    method before crossing the group boundary. -/
namespace Vive.Core.Reference.Library.TaskGroup.Aggregate

open Interleaving.CallTree (Boundary cut projectedOracle Waiting boundary)
open Interleaving.Hosted (Driver)
variable {c : Config} {x : Request c} {d : Driver σ} {load : σ → Store} {h k : Store}

structure Build (c : Config) (p : Checked) (q : CheckedProc) (pt : Point) (signal : String) (l : Layout) (pc : Nat) where
  head : Head
  start : Path c p q (.allocate true) pt (head.make c (num 0) (o .empty)) 1
  more : ∀ a b, Path c p q (.building a b) (head.build c) (head.make c (w .next) (o .inserted))
  bypass : Path c p q (.built false) (head.build c) (l.submit pc)
  set_ : Visit c p q (.built true) (head.build c) signal live
  done_ : Path c p q (.built true) (set_.next true live) (l.submit pc)

def branches? {α : Bool → Prop} (f : ∀ b, Option (PLift (α b))) : Option (PLift (∀ b, α b)) := do
  let yes ← f true
  let no ← f false
  return ⟨fun | true => yes.down | false => no.down⟩

def build? (c : Config) (view : Boundary p) (q : CheckedProc) (pt : Point) (signal : String) (l : Layout) (pc : Nat)
    (head : Head) : Option (Build c p q pt signal l pc) := do
  let start ← path? c view q (.allocate true) pt (head.make c (num 0) (o .empty)) 1
  let step ← branches? fun a => branches? fun b =>
    path? c view q (.building a b) (head.build c) (head.make c (w .next) (o .inserted)) (again := true)
  let bypass ← path? c view q (.built false) (head.build c) (l.submit pc)
  let set_ ← visit? c view q (.built true) (head.build c) signal live
  let done_ ← path? c view q (.built true) (set_.next true live) (l.submit pc)
  return ⟨head,start.down,step.down,bypass.down,set_,done_.down⟩

theorem Build.construct (b : Build c p q pt signal l pc) (count : i + n = c.size)
    (exec : Active p q oracle (b.head.build c) (building x i) a stop mem z) :
    Active p q oracle (b.head.build c) (building x c.size) a stop mem z := by
  induction n generalizing i with
  | zero => simp only [Nat.add_zero] at count; rwa [count] at exec
  | succ n ih =>
    let s := building x i
    have ok : s.valid (.building x.special s.matches) := ⟨show i < c.size by omega,rfl,rfl⟩
    have step := (b.more _ _).go (fillStep (x := x) (i := i)) ok rfl rfl exec
    exact ih (i := i+1) (by omega) step

private theorem signal {f : TokenMethod p .request} (b : Build c p q pt f.method.name l pc)
    (given : Ports p (projectedOracle d load) id j ty)
    (source_ : Exec d load p q (b.head.build c) (building x c.size) (opened h x.key false) stop mem k) :
    Exec d load p q (l.submit pc) (building x c.size) (opened h x.key x.prior) stop mem k := by
  let t := building x c.size
  cases flag : x.prior
  · exact b.bypass.go (x := t) filled ⟨rfl,flag⟩ rfl rfl source_
  · obtain ⟨_,resp,_,sent,resume_⟩ := b.set_.receive (s := t) ⟨rfl,flag⟩ source_
    obtain ⟨kept,yes,seen,host⟩ := f.signals given sent
    have tail := resume_ t live kept.symm rfl rfl rfl seen
    rw [yes,host] at tail
    exact b.done_.go (x := t) filled ⟨rfl,flag⟩ rfl rfl tail

theorem Build.ready {f : TokenMethod p .request} (b : Build c p q pt f.method.name l pc)
    (given : Ports p (projectedOracle d load) id j ty) (ok : x.init.1)
    (source_ : Exec d load p q pt (building x) (opened h x.key false) stop mem k) :
    Exec d load p q (l.submit pc) (building x.funded c.size) (opened h x.key x.prior) stop mem k := by
  have start_ := b.start.go (fillZero (x := x)) ok rfl rfl source_
  exact signal (x := x.funded) b given (b.construct (Nat.zero_add _) start_)

end Vive.Core.Reference.Library.TaskGroup.Aggregate
