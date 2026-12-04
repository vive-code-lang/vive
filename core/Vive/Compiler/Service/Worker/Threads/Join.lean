-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Threads
import Vive.C.Service.Body.Scheduling.Threads.Join.Cases
import Vive.C.Service.Body.Scheduling.Threads.Join.Wait
import Vive.C.Service.Body.Scheduling.Threads.Join.Accounting

/-!
# Refining the emitted C worker with pending pthread joins

Explicitly waiting for a handle leaves the set of ordinary
worker results unchanged at each effect budget. A failing join
or cancellation mask has a real live handle and an abort branch
in the preprocessed C, before an ordinary response is emitted.
-/
namespace Vive.Compiler.Service.Worker.Threads

open C.Service.Body.Scheduling
open C.Service.Body.Scheduling.Threads.Join

variable {c : Product p trusted opts} {m : Backend}

theorem Certificate.explicit (proof : Certificate c m) :
    (∃ book, Process m.defs cfg proof.body pick k s book) ↔ Starting.run m.defs cfg proof.body pick k = some s :=
  exact_ (proof.history cfg).choose_spec

theorem Certificate.delivered (proof : Certificate c m) :
    Delivered m.defs cfg proof.body pick n w ↔ (driver m.defs pick .effect).worker cfg proof.body.input n = some w :=
  returns (proof.history cfg).choose_spec

theorem Certificate.parked (proof : Certificate c m) (run : Process m.defs cfg proof.body pick k s book) :
    Proper book s := run.proper (rules (proof.history cfg).choose_spec)

theorem Certificate.joined (proof : Certificate c m) (run : Process m.defs cfg proof.body pick k s book)
    (done_ : s.1 = .done code local_) (path : Path) :
    (book path).waiting = none ∧ (book path).created = (book path).calls ∧ (book path).calls = (book path).returns :=
  run.allJoined (rules (proof.history cfg).choose_spec) done_ path

theorem Certificate.aborts (proof : Certificate c m) :
    Aborted m.defs cfg proof.body pick n s path h kind ↔ Starting.run m.defs cfg proof.body pick n = some s ∧ AtFault kind s path h :=
  abort_iff (proof.history cfg).choose_spec

theorem Certificate.abortOrigin (proof : Certificate c m) (bad : Aborted m.defs cfg proof.body pick n s path h kind) :
    C.Service.Body.Parser.Pthreads.Describes proof.texts h.saved.parent.frame.fn h.saved.parent.frame.next h.saved.site := by
  obtain ⟨here,fault⟩ := proof.aborts.mp bad
  obtain ⟨_,_,start,log⟩ := proof.records cfg pick n
  cases Option.some.inj (start.symm.trans here)
  obtain ⟨known,issued⟩ := fault.live
  obtain ⟨_,born,at_⟩ := log.active known issued
  exact C.Service.Body.Parser.Pthreads.verified proof.sources at_ born.2.2.1

end Vive.Compiler.Service.Worker.Threads
