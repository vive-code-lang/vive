-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Targets
import Vive.Compiler.Service.Worker.Threads.Join

/-!
# Protocol histories in all native profiles

A reported history supplies the corresponding invariant for the
exact parsed main and worker definitions of any chosen target.
A pthread join or abort identifies the corresponding source site.
-/
namespace Vive.Compiler.Service.Worker.Targets.Family

open C.Service (Profile)
open C.Service.Body.Scheduling.Threads.Join (Aborted)
variable {c : Product p trusted opts}

private def recorded {P : Profile → Prop} (checks : (t : Profile) → Option (PLift (P t))) :=
  Profile.all.all (fun t => (checks t).isSome)

private theorem history {P : Profile → Prop} {checks : (t : Profile) → Option (PLift (P t))}
    (ok : recorded checks) (t : Profile) : P t :=
  ((checks t).get (List.all_eq_true.mp ok t t.listed)).down

def channelHistory (all : Family c) := recorded (fun t => (all t).channel?)

theorem channel (all : Family c) (t : Profile) (ok : channelHistory all) :
    Channel.Certificate (backendFor c.unit t).defs (all t).order.image.body :=
  history ok t

def transactionHistory (all : Family c) := recorded (fun t => (all t).transaction?)

theorem transaction (all : Family c) (t : Profile) (ok : transactionHistory all) :
    Transaction.Certificate (backendFor c.unit t).defs (all t).order.image.body :=
  history ok t

def pthreadLifetime (all : Family c) := recorded (fun t => (all t).threads?)

theorem threads (all : Family c) (t : Profile) (ok : pthreadLifetime all) :
    Threads.Certificate (backendFor c.unit t).defs (all t).order.image.body (C.Service.Body.Parser.select c.unit t).definitions :=
  history ok t

theorem joinOrigin (all : Family c) (p : Profile) (ok : pthreadLifetime all)
    (log : C.Service.Body.Scheduling.Threads.Recorded (backendFor c.unit p).defs (all p).order.image.body.input
      cfg pick k (past ++ e::future) t)
    (retired : e.action = .retire key l r) (started : key.parallel) :
    (∃ born ∈ past, born.path = e.path ∧ born.action = .create key) ∧
      ∃ text ∈ c.unit.definitions, ∃ preprocessed piece, C.Service.Body.Parser.original p text = some preprocessed ∧
        C.Service.Body.Parser.Pthreads.snippet preprocessed key.saved.parent.frame.fn key.saved.parent.frame.next = some piece ∧
        piece.matches_ key.saved.site := by
  obtain ⟨born,origin⟩ := (threads all p ok).source log retired started
  exact ⟨born,C.Service.Body.Parser.Pthreads.selected origin⟩

theorem abortOrigin (all : Family c) (p : Profile) (ok : pthreadLifetime all)
    (failed : Aborted (backendFor c.unit p).defs cfg (all p).order.image.body pick n s path key reason) :
    ∃ text ∈ c.unit.definitions, ∃ preprocessed piece, C.Service.Body.Parser.original p text = some preprocessed ∧
      C.Service.Body.Parser.Pthreads.snippet preprocessed key.saved.parent.frame.fn key.saved.parent.frame.next = some piece ∧
      piece.matches_ key.saved.site :=
  C.Service.Body.Parser.Pthreads.selected ((threads all p ok).abortOrigin failed)

end Vive.Compiler.Service.Worker.Targets.Family
