-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Threads.Join.Realize

/-!
# The two abrupt pthread outcomes of a generated scope

A nonzero pthread_join return calls abort. A new trampoline
also aborts if it cannot disable cancellation. Either outcome
may occur while other threads still have live frames. Its
predecessor is a normal prefix carrying the corresponding lease.
-/
namespace Vive.C.Service.Body.Scheduling.Threads.Join

inductive Fault where
  | join
  | mask
  deriving DecidableEq

structure CanMask (here : Option Entry) (lease : Lease) : Prop where
  owner : here.map Entry.lease = some lease
  started : lease.parallel
  queued : here.map Entry.child = some .queued

def AtFault (kind : Fault) (s : State) (p : Path) (key : Lease) :=
  match kind with
  | .join => CanCall (atPath s p) key
  | .mask => CanMask (atPath s p) key

theorem AtFault.live (ok : AtFault kind s p h) : Threads.live s p = some h ∧ h.parallel := by
  cases kind <;> exact ⟨ok.owner,ok.started⟩

inductive Aborted (defs : Definitions) (cfg : Vive.Runtime.Service.RunOptions) (main : Wrapper) (pick : Starting.Decisions)
    (count : Nat) (s : State) (p : Path) (key : Lease) : Fault → Prop
  | join (prefix_ : Process defs cfg main pick count s book) (issued : (book p).waiting = some key) :
      Aborted defs cfg main pick count s p key .join
  | mask (prefix_ : Process defs cfg main pick count s book) (new_ : CanMask (atPath s p) key) :
      Aborted defs cfg main pick count s p key .mask

theorem abort_iff (ok : Examined defs cfg main (monitor defs) n .effect .either) :
    Aborted defs cfg main pick k s p h kind ↔ Starting.run defs cfg main pick k = some s ∧ AtFault kind s p h := by
  constructor
  · intro fail
    cases fail with
    | join run got => exact ⟨run.projects,run.proper (rules ok) p h got⟩
    | mask run got => exact ⟨run.projects,got⟩
  · rintro ⟨at_,eligible⟩
    obtain ⟨_,past⟩ := (exact_ ok).mpr at_
    cases kind with
    | join =>
      obtain ⟨_,issued,ready⟩ := past.issue (past.proper (rules ok)) eligible
      exact .join issued ready
    | mask => exact .mask past eligible

end Vive.C.Service.Body.Scheduling.Threads.Join
