-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Starting.Refusal

/-!
# Worker progress for arbitrary operating-system startup decisions

Every delivered result agrees with the selected service response,
including on a schedule that can starve a lane. Under recurrent
lane selection, the process settles. A successful creation is
necessary only where the emitted branch requires it.
-/
namespace Vive.C.Service.Body.Scheduling.Starting

open Vive.Runtime.Service (RunOptions)

variable {pick : Decisions} {defs : Definitions} {cfg : RunOptions} {profile : Profile}

theorem Plan.stable (ok : Plan defs cfg main predicate budget profile) (fair : Recurrent (Prod.fst ∘ pick)) :
    ∃ d s, (Prompt (Prod.fst ∘ pick) → d ≤ budget) ∧ Quiet defs cfg .either s ∧
      (Failure.halted s ∨ predicate s) ∧ ∀ k ≥ d, run defs cfg main pick k profile.granularity = some s := by
  obtain ⟨a,ran,ready⟩ := ok
  have tries : Recurrent (Starts.either.lanes (packed ∘ pick)) := by rwa [lanes_either]
  obtain ⟨d,s,bound,quiet,hit,rest⟩ := ready.settles tries 0
  rw [lanes_either] at bound
  exact ⟨d,s,bound,quiet,Bool.or_eq_true_iff.mp hit,fun k enough => by rw [←encoded,from_boot ran,rest.at enough]⟩

theorem Plan.settles (ok : Plan defs cfg main predicate budget profile) (fair : Recurrent (Prod.fst ∘ pick))
    (supplied : Supplied defs cfg main pick profile.granularity) :
    ∃ d s, (Prompt (Prod.fst ∘ pick) → d ≤ budget) ∧ Quiet defs cfg .either s ∧ predicate s ∧
      ∀ k ≥ d, run defs cfg main pick k profile.granularity = some s := by
  obtain ⟨d,s,bound,idle,out,keep⟩ := ok.stable fair
  exact ⟨d,s,bound,idle,out.resolve_left (ok.safe supplied (keep d (Nat.le_refl _))),keep⟩

theorem Plan.completed (ok : Plan defs cfg main (matching main expected) budget profile)
    (got : (driver defs pick profile.granularity).worker cfg main.input k = some worker) :
    ∃ done, main.finish worker = .ok done ∧ expected = some done.answer := by
  obtain ⟨s,hit,plan⟩ := ok.throughout pick k
  change (run defs cfg main pick k profile.granularity).bind _ = _ at got
  rw [hit] at got
  have real : result main.input.slots.length s = some worker := got
  rcases Bool.or_eq_true_iff.mp (plan.final (returned real)) with early | matched
  · obtain ⟨task,w⟩ := s
    have : task = .exit 70 := Failure.exit_iff.mp early
    simp [result,this] at real
  · exact published matched real

theorem Plan.completes (ok : Plan defs cfg main (matching main (some answer)) budget profile) (fair : Recurrent (Prod.fst ∘ pick))
    (supplied : Supplied defs cfg main pick profile.granularity) :
    ∃ d worker done, (Prompt (Prod.fst ∘ pick) → d ≤ budget) ∧ main.finish worker = .ok done ∧ done.answer = answer ∧
      ∀ k ≥ d, (driver defs pick profile.granularity).worker cfg main.input k = some worker := by
  obtain ⟨d,s,le,_,matched,rest⟩ := ok.settles fair supplied
  obtain ⟨worker,done,out,ret,eq⟩ := delivered matched
  refine ⟨d,worker,done,le,ret,eq,fun k enough => ?_⟩
  change (run defs cfg main pick k profile.granularity).bind _ = _
  rw [rest k enough]
  exact out

theorem Plan.pending (ok : Plan defs cfg main (matching main none) budget profile) (pick : Decisions) (k : Nat) :
    (driver defs pick profile.granularity).worker cfg main.input k = none := by
  cases hit : (driver defs pick profile.granularity).worker cfg main.input k
  · rfl
  · obtain ⟨_,_,bad⟩ := ok.completed hit
    cases bad

end Vive.C.Service.Body.Scheduling.Starting
