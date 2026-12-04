-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Targets

/-!
# Pthread handle lifetimes in all active preprocessing profiles

Obtain the exact history certificate of a chosen target when
the public coverage query reports pthread lifetime accounting.
-/
namespace Vive.Compiler.Service.Worker.Targets

open C.Service (Profile)
namespace Family
variable {c : Product p trusted opts}

def verifiedThreads (all : Family c) (t : Profile) :=
  (all t).threads?.any fun proof => proof.texts == (C.Service.Body.Parser.select c.unit t).definitions

def pthreadLifetime (all : Family c) := Profile.all.all (verifiedThreads all)

private theorem has (all : Family c) (t : Profile) (ok : pthreadLifetime all) : (all t).threads?.isSome := by
  have check := List.all_eq_true.mp ok t t.listed
  cases found : (all t).threads? <;> simp_all [verifiedThreads]

def threads (all : Family c) (t : Profile) (ok : pthreadLifetime all) :
    Threads.Certificate c (backendFor c.unit t) :=
  (all t).threads?.get (has all t ok)

theorem texts (all : Family c) (t : Profile) (ok : pthreadLifetime all) :
    (threads all t ok).texts = (C.Service.Body.Parser.select c.unit t).definitions := by
  have check := List.all_eq_true.mp ok t t.listed
  unfold verifiedThreads at check
  have eq : (all t).threads? = some (threads all t ok) := (Option.some_get _).symm
  rw [eq] at check
  exact eq_of_beq check

theorem joinOrigin (all : Family c) (p : Profile) (ok : pthreadLifetime all)
    (log : C.Service.Body.Scheduling.Threads.Recorded (backendFor c.unit p).defs (threads all p ok).body.input
      cfg pick k (past ++ e::future) t)
    (retired : e.action = .retire key l r) (started : key.parallel) :
    (∃ born ∈ past, born.path = e.path ∧ born.action = .create key) ∧
      ∃ text ∈ c.unit.definitions, ∃ preprocessed piece, C.Service.Body.Parser.original p text = some preprocessed ∧
        C.Service.Body.Parser.Pthreads.snippet preprocessed key.saved.parent.frame.fn key.saved.parent.frame.next = some piece ∧
        piece.matches_ key.saved.site := by
  obtain ⟨born,origin⟩ := (threads all p ok).source log retired started
  rw [texts] at origin
  exact ⟨born,C.Service.Body.Parser.Pthreads.selected origin⟩

end Family

end Vive.Compiler.Service.Worker.Targets
