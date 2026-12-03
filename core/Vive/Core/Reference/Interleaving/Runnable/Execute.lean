-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Runnable.Certificate

/-! The executable reference runner checks its fuel after checking for
    a terminal result. Its only diagnostic on a runnable graph is fuel
    exhaustion; declared faults are returned terminal results. -/
namespace Vive.Core.Reference.Interleaving.Runnable
open Scheduler (Task World Outcome)

private theorem loop {xs : List Nat} {f : Nat → α → Result (ForInStep α)} {P : α → Prop}
    (start : P initial) (take : ∀ tick s, P s → ∃ next, f tick s = .ok next ∧
      match next with | .done _ => True | .yield u => P u) :
    ∃ last, forIn xs initial f = .ok last := by
  induction xs generalizing initial with
  | nil => exact ⟨_,rfl⟩
  | cons tick rest ih =>
    obtain ⟨next,ok,kept⟩ := take tick _ start
    rw [List.forIn_cons,ok]
    cases next with
    | done => exact ⟨_,rfl⟩
    | yield => exact ih kept

private abbrev State := MProd (Option Outcome) (MProd Task World)

/-- The only possible error from the executable loop is its explicit
    fuel diagnostic. Protocol waits may consume the entire budget. -/
theorem Progress.execute (ready : Progress p cfg policy q args memory Hosted.closed () (fun _ _ => true))
    (failed : Scheduler.execute p q args (grants q) cfg policy fuel memory = .error reason) :
    reason = s!"execution has not returned after {fuel} steps" := by
  unfold Scheduler.execute at failed
  unfold Progress boot Authority.boot at ready
  generalize Scheduler.privateBanks _ _ _ = first at ready failed
  obtain ⟨banks,world⟩ := first
  dsimp only at ready failed
  generalize eq : (forIn (_ : Std.Range) _ _ : Result State) = walked at failed
  have ok : ∃ out, walked = .ok out := by
    rw [←eq,Std.Range.forIn_eq_forIn_range']
    apply loop (P := fun s : State => Throughout p cfg policy Hosted.closed s.snd.fst s.snd.snd () (fun _ _ => true)) ready
    intro tick ⟨_,current,w⟩ live
    dsimp only
    split
    · exact ⟨_,rfl,trivial⟩
    · simp only [pure,Except.pure,bind,Except.bind]
      split
      · exact ⟨_,rfl,trivial⟩
      · obtain ⟨_,_,step,next⟩ := live.next tick
        rw [step]
        exact ⟨_,rfl,next⟩
  obtain ⟨⟨done,_,_⟩,rfl⟩ := ok
  cases done <;> cases failed
  rfl

end Vive.Core.Reference.Interleaving.Runnable
