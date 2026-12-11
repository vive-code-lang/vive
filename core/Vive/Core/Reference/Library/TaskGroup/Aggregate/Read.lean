-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Aggregate.Build

/-! If the returned job prefix has length k, the indexed
    collector starts at k and consumes positions k through
    n−1. Its sum plus the deferred prefix sum equals the
    original total and starting offset. -/
namespace Vive.Core.Reference.Library.TaskGroup.Aggregate

open Interleaving.CallTree (Boundary)

variable {c : Config} {x : Request c}

structure Read (c : Config) (p : Checked) (q : CheckedProc) (pt query : Point) where
  head : Head
  start : ∀ flag, Path c p q (.built flag) pt (head.items c (w .kept) (opening flag) (o .full))
  body : ∀ tag, Path c p q (.read tag) (head.read c) (head.items c (w .next) (w .plus) (o .taken))
  done_ : Path c p q .completed (head.read c) query 2

def read? (c : Config) (view : Boundary p) (q : CheckedProc) (pt query : Point) (head : Head) : Option (Read c p q pt query) := do
  let start ← branches? fun flag => path? c view q (.built flag) pt (head.items c (w .kept) (opening flag) (o .full))
  let body ← branches? fun tag => path? c view q (.read tag) (head.read c)
    (head.items c (w .next) (w .plus) (o .taken)) (again := true)
  let done_ ← path? c view q .completed (head.read c) query 2
  return ⟨head,start.down,body.down,done_.down⟩

theorem Request.subtotal_succ (x : Request c) : x.subtotal (i+1) = x.subtotal i + x.weight i := rfl
theorem exchange (a b v : UInt64) : a+b+v = a+v+b := by rw [UInt64.add_assoc,UInt64.add_comm b,←UInt64.add_assoc]

private theorem balance (x : Request c) (h : v + x.subtotal (i+1) = (a + x.weight i) + x.subtotal c.size) :
    v+x.subtotal i = a+x.subtotal c.size := by
  rw [Request.subtotal_succ,←UInt64.add_assoc,exchange a] at h
  exact (UInt64.add_left_inj _).mp h

theorem Read.walk (r : Read c p q pt dst) (count : i+n = c.size)
    (exec : Active p q oracle (r.head.read c) (collecting x k flag i a) h stop mem z) :
    ∃ t, t + x.subtotal i = a + x.subtotal c.size ∧
      Active p q oracle (r.head.read c) (collecting x k flag c.size t) h stop mem z := by
  induction n generalizing i a with
  | zero =>
    rw [Nat.add_zero] at count
    subst i
    exact ⟨a,rfl,exec⟩
  | succ n ih =>
    have valid_ : (collecting x k flag i a).valid (.read (x.status i)) := ⟨show i < c.size by omega,rfl⟩
    have step := (r.body _).go nextRead valid_ rfl rfl exec
    obtain ⟨t,eq,end_⟩ := ih (i := i+1) (by omega) step
    exact ⟨t,balance x eq,end_⟩

theorem Read.finish {l : Layout} (r : Read c p q pt (l.query pc)) (kept : k ≤ c.size)
    (before : x.prior = true → k = c.size)
    (exec : Active p q oracle pt (after x k flag) h stop mem z) :
    ∃ t, t + x.subtotal k = x.bias true + x.subtotal c.size ∧
      Active p q oracle (l.query pc) (collecting x.retired k flag c.size t) h stop mem z := by
  have valid_ : (after x k flag).valid (.built x.prior) := ⟨rfl,rfl⟩
  have step := (r.start x.prior).go enterRead valid_ rfl rfl exec
  obtain ⟨t,eq,end_⟩ := r.walk (n := c.size-k) (i := k) (by omega) step
  have init : x.starting k = x.bias true := by
    by_cases sel : x.prior = true
    · rw [before sel]; rfl
    · simp [Request.starting,Request.bias,sel]
  rw [init] at eq
  exact ⟨t,eq,r.done_.go queryReady rfl rfl rfl end_⟩

end Vive.Core.Reference.Library.TaskGroup.Aggregate
