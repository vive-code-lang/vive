-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Observation

/-!
# The native driver with independent pthread creation outcomes

Each turn obtains its selected lane and a creation decision. The
packed search selector reproduces that exact driver, including
its full state at every budget.
-/
namespace Vive.C.Service.Body.Scheduling.Starting

open Vive.Runtime.Service (RunOptions)

abbrev Decisions := Nat → Nat × Bool

def run (defs : Definitions) (cfg : RunOptions) (main : Wrapper) (pick : Decisions)
    (k : Nat) (g : Granularity := .effect) :=
  let machine := driver defs pick g
  machine.walk cfg 0 k (machine.start main.input)

variable {pick : Decisions} {defs : Definitions} {cfg : RunOptions} {g : Granularity}

theorem encoded : execution defs cfg main (packed ∘ pick) k g .either = run defs cfg main pick k g := by
  have eq : session defs (packed ∘ pick) g .either = driver defs pick g := by simp [session]
  simp only [execution,eq,run]

abbrev Plan (defs : Definitions) (cfg : RunOptions) (main : Wrapper) (predicate : State → Bool) (budget : Nat)
    (profile : Profile := .fine) := Examined defs cfg main (profile.observing defs predicate .either) budget profile.granularity .either

theorem Plan.throughout (ok : Plan defs cfg main predicate budget profile) (pick : Decisions) (k : Nat) :
    ∃ s, run defs cfg main pick k profile.granularity = some s ∧
      Resolves defs cfg .either (profile.observing defs predicate .either) budget s := by
  rw [←encoded]
  exact Examined.throughout ok (packed ∘ pick) k

theorem Plan.protection (ok : Plan defs cfg main predicate budget profile) (sep : profile.separate)
    (seen : run defs cfg main pick k profile.granularity = some s) (created : Bool) :
    Inventory.Separated s.2 s.1 ∧ Shield defs s created := by
  obtain ⟨_,got,proof⟩ := ok.throughout pick k
  cases Option.some.inj (got.symm.trans seen)
  exact Profile.storage sep (Profile.creation proof.invariant created).1

theorem Plan.publication (ok : Plan defs cfg main predicate budget) (pick : Decisions) (k : Nat) :
    ∃ events s, run defs cfg main pick k = some s ∧
      Publishing.Recorded defs main.input cfg (packed ∘ pick) k events s .either := by
  rw [←encoded]
  exact Examined.publication ok (fun _ h i => Profile.checked (Profile.creation h _).1) (packed ∘ pick) k

def forward (defs : Definitions) (cfg : RunOptions) (decision : Nat × Bool) (s : State) :=
  if s.1.stopped then some s else (step defs decision.1 decision.2 s).run cfg

private theorem append_one (k : Nat) (s : Option State) (i : Nat) :
    (driver defs pick g).walk cfg i (k+1) s =
      ((driver defs pick g).walk cfg i k s).bind (forward defs cfg (pick (i+k))) := by
  induction k generalizing s i with
  | zero =>
    cases s with
    | none => rfl
    | some s => cases done_ : s.1.stopped <;> simp [Driver.walk,driver,forward,done_]
  | succ k ih =>
    cases s with
    | none => rfl
    | some s =>
      rw [Driver.walk,Driver.walk]
      by_cases done_ : s.1.stopped
      · simp [driver,forward,done_]
      · have next : (driver defs pick g).next i s = some (step defs (pick i).1 (pick i).2 s) := by simp [driver,done_]
        simp only [next,ih,show i+1+k=i+(k+1) by omega]

theorem onward (h : run defs cfg main pick k g = some s) :
    run defs cfg main pick (k+1) g = forward defs cfg (pick k) s := by
  unfold run
  dsimp only
  rw [append_one, Nat.zero_add]
  rw [show (driver defs pick g).walk cfg 0 k ((driver defs pick g).start main.input) = some s from h]
  rfl

end Vive.C.Service.Body.Scheduling.Starting
