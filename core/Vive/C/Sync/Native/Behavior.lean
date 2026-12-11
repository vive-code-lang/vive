-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Native.Export

/-! The observable results of the emitted public C include the publication, complete primitive journal and final atomic table. Fresh non-null allocation decisions are exactly the identities admitted by the physical protocol. Each possible protocol result is realizable, and every admissible returned C execution has that form. -/
namespace Vive.C.Sync.Native

open Atomic (Heap)
open Scheduled (Note)
variable {h : Heap}

def Behavior (u : TranslationUnit) (entry text : String) (old : Option UInt64) (base : Heap)
    (v : Option UInt64) (xs : List Note) (after_ : Heap) :=
  ∃ (d : Decision base) (ss : List Joined.Side), d.nonNull ∧
    invocation u entry (bound (program u)) text old true d ss = some ⟨published old v,xs,after_⟩

private theorem value_eq (ok : published old v = published old given) : v = given := by
  cases v <;> cases given <;> simp_all [published,Option.orElse]

def Returned (p : Callback.Workers.Program) (sym text : String) (base : Heap)
    (v : Option UInt64) (xs : List Note) (after_ : Heap) :=
  ∃ (d : Decision base) (ss : List Joined.Side), d.nonNull ∧
    execute p (bound p) text sym d ss = some (answer v xs after_)

private theorem inject (eq : result v = result u) : v = u := by
  have same := congrArg (fun r => r.slots.head?.bind Callback.Workers.Cell.word?) eq
  simpa [result] using same

theorem Plan.behaviors (pl : Plan p sym cfg seed) (lib : Atomic.Checked text) (enabled : cfg.active seed) :
    Returned p sym text h v xs after_ ↔ Joined.Possible cfg seed h xs v ∧ after_ = h := by
  constructor
  · rintro ⟨d,ss,ok,done_⟩
    obtain ⟨val,r,eq,free⟩ := pl.observed lib (Nat.le_refl _) enabled done_
    have v_ : v = val := inject (congrArg Run.state eq)
    have heap : after_ = h := congrArg Run.heap eq
    exact ⟨v_ ▸ ⟨r,free ok⟩,heap⟩
  · rintro ⟨poss,rfl⟩
    exact pl.witness lib (Nat.le_refl _) enabled poss

theorem Binding.behaviors (binding : Binding p q u entry sym) (lib : Atomic.Checked text) :
    Behavior u entry text old h v xs after_ ↔ Joined.Possible binding.source.config binding.source.seed h xs v ∧ after_ = h := by
  constructor
  · rintro ⟨d,ss,pos,ran⟩
    simp [invocation,binding.found] at ran
    obtain ⟨out,exec,done_⟩ := Option.bind_eq_some.mp ran
    obtain ⟨val,story,eq,free⟩ := binding.worker.observed lib (Nat.le_refl _) binding.source.enabled exec
    rw [eq,delivery] at done_
    have payload := Option.some.inj done_
    have log : out.history = xs := congrArg Run.history payload
    have v_ : val = v := value_eq (congrArg Run.state payload)
    have heap : h = after_ := congrArg Run.heap payload
    rw [←log,←v_,←heap]
    exact ⟨⟨story,free pos⟩,rfl⟩
  · rintro ⟨poss,rfl⟩
    obtain ⟨d,ss,nonnull,got⟩ := binding.worker.witness lib (Nat.le_refl _) binding.source.enabled poss
    exact ⟨d,ss,nonnull,binding.publishes got⟩

end Vive.C.Sync.Native
