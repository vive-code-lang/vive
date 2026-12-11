-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Aggregate.Read

/-! Read the actual final token and add the configured
    signal penalty. Draining k residual records contributes
    their entire weighted prefix before both the job storage
    and the token are retired. -/
namespace Vive.Core.Reference.Library.TaskGroup.Aggregate

open Interleaving.CallTree (Boundary cut projectedOracle Waiting boundary)
open Interleaving.Hosted (Driver)
variable {c : Config} {x : Request c} {d : Driver σ} {load : σ → Store} {h k : Store}

structure Drain (c : Config) (p : Checked) (q : CheckedProc) (l : Layout) (pc : Nat) (query release : String) where
  at_ : Nat
  check : Visit c p q .idle (l.query pc) query poll
  enter : Path c p q .idle (check.next true polled) (l.remove at_ (w .raised) (o .rest))
  advance : Path c p q .take (l.drain at_) (l.remove at_ (w .more) (o .popped))
  finish : Terminal c p q (l.drain at_) .empty release true 2

def drain? (c : Config) (view : Boundary p) (q : CheckedProc) (l : Layout) (pc : Nat) (query release : String) (at_ : Nat) :
    Option (Drain c p q l pc query release) := do
  let check ← visit? c view q .idle (l.query pc) query poll
  let enter ← path? c view q .idle (check.next true polled) (l.remove at_ (w .raised) (o .rest))
  let advance ← path? c view q .take (l.drain at_) (l.remove at_ (w .more) (o .popped)) (again := true)
  let finish ← terminal? c view q (l.drain at_) .empty release true 2
  return ⟨at_,check,enter.down,advance.down,finish⟩

theorem Drain.walk (s : Drain c p q l pc sym sym')
    (run_ : Active p q oracle (l.drain s.at_) (collecting x n f i a) init stop mem z) :
    Active p q oracle (l.drain s.at_) (collecting x n f 0 (a+x.subtotal i)) init stop mem z := by
  induction i generalizing a with
  | zero => rw [show x.subtotal 0 = 0 from rfl,UInt64.add_zero]; exact run_
  | succ i ih =>
    have valid_ : (collecting x n f (i+1) a).valid .take := Nat.zero_lt_succ i
    have step := s.advance.go drainStep valid_ rfl rfl run_
    rw [Request.subtotal_succ,←UInt64.add_assoc,exchange]
    exact ih step

theorem Drain.result {f : TokenMethod p .requested} {g : TokenMethod p .release}
    (stage : Drain c p q l pc f.method.name g.method.name) (given : Ports p (projectedOracle d load) id j ty)
    (fresh_ : h.tokens x.key = none)
    (run_ : Exec d load p q (l.query pc) (collecting x n flag c.size acc) (opened h x.key flag) stop mem k) :
    Lane.ReturnsAs stop true (output x.workers x.reject (acc+x.subtotal n+Request.bonus c flag)) ∧
      mem = Request.release c x.mem ∧ k = h := by
  let v := collecting x n flag c.size acc
  obtain ⟨_,resp,_,sent,resume_⟩ := stage.check.receive (s := v) True.intro run_
  obtain ⟨mem_,yes,seen,host⟩ := f.reads given sent
  have rest := resume_ v polled mem_.symm rfl rfl rfl seen
  rw [yes,host] at rest
  have first_ := stage.enter.go (x := v) queried True.intro rfl rfl rest
  have ended := stage.walk first_
  let a := acc + Request.bonus c flag + x.subtotal n
  let y := collecting x n flag 0 a
  have hit := stage.finish.returned (s := y) g rfl given fresh_ ended
  rw [exchange acc (x.subtotal n)]
  exact hit

end Vive.Core.Reference.Library.TaskGroup.Aggregate
