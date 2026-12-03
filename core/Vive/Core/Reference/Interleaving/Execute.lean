-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.History

namespace Vive.Core.Reference.Interleaving.Schedule
open Scheduler (Activation World Task Outcome)

@[simp] theorem idle : run p cfg policy (.returned stop held banks) w ticks = .ok (.returned stop held banks,w) := by
  induction ticks with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- The executable tests for completion at its last tick before
    issuing its fuel diagnostic. -/
def finish (fuel : Nat) : Task × World → Result Outcome
  | (.returned stop held banks,w) => .ok (Scheduler.report stop held banks w)
  | _ => .error s!"execution has not returned after {fuel} steps"

/-- The complete executable result, including early exits, bank
    receipts and errors, is obtained by visiting precisely the first
    fuel ticks. Visits after a terminal result are idle. -/
theorem execute_eq :
    Scheduler.execute p root args grants cfg policy fuel memory =
      (let initial := Scheduler.boot root args grants memory 17
       run p cfg policy initial.1 initial.2 (List.range fuel) >>= finish fuel) := by
  unfold Scheduler.execute
  generalize Scheduler.boot _ _ _ _ _ = initial
  obtain ⟨t,w⟩ := initial
  dsimp only
  have fresh : fuel ∉ List.range fuel := by simp
  have len : ([:fuel+1] : Std.Range).size = fuel+1 := by simp [Std.Range.size]
  rw [Std.Range.forIn_eq_forIn_range',len,← List.range_eq_range',List.range_succ]
  generalize List.range fuel = ticks at *
  induction ticks generalizing t w with
  | nil =>
    cases t <;> simp [run,finish,pure,Except.pure,bind,Except.bind,List.forIn_cons] <;> rfl
  | cons tick rest ih =>
    have different : tick ≠ fuel := fun eq => fresh (by simp [eq])
    have avail : (tick == fuel) = false := by simp [different]
    have after : fuel ∉ rest := fun h => fresh (.tail _ h)
    rw [List.cons_append,List.forIn_cons,run]
    cases t
    case returned => simp [idle,finish,Scheduler.step,Scheduler.visit,pure,Except.pure,bind,Except.bind]
    all_goals
      simp only [avail,Bool.false_eq_true,↓reduceIte,pure_bind]
      generalize Scheduler.step _ _ _ tick _ _ = moved
      cases moved with
      | error e => rfl
      | ok pair => exact ih _ _ after

theorem run_append : run p cfg policy t w (xs ++ ys) =
    run p cfg policy t w xs >>= fun next => run p cfg policy next.1 next.2 ys := by
  induction xs generalizing t w with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append,run]
    cases Scheduler.step p cfg policy i w t with
    | error => rfl
    | ok next => exact ih

/-- The terminal worker and world at the exact requested budget
    determine the whole public result. -/
theorem executed_iff :
    Scheduler.execute p root args grants cfg policy fuel memory = .ok out ↔
      let initial := Scheduler.boot root args grants memory 17
      ∃ stop held banks w, run p cfg policy initial.1 initial.2 (List.range fuel) = .ok (.returned stop held banks,w) ∧
        out = Scheduler.report stop held banks w := by
  rw [execute_eq]
  dsimp only
  constructor
  · intro done
    obtain ⟨⟨task,w⟩,ran,ended⟩ := Result.bind_ok done
    cases task <;> cases ended
    exact ⟨_,_,_,_,ran,rfl⟩
  · rintro ⟨_,_,_,_,ran,rfl⟩
    rw [ran]
    rfl

/-- Each larger budget produces the same complete outcome. -/
theorem execute_more (done : Scheduler.execute p root args grants cfg policy count memory = .ok out)
    (more : count ≤ fuel) : Scheduler.execute p root args grants cfg policy fuel memory = .ok out := by
  obtain ⟨stop,held,banks,w,ran,projected⟩ := executed_iff.mp done
  refine executed_iff.mpr ⟨stop,held,banks,w,?_,projected⟩
  have bound : fuel = count + (fuel-count) := by omega
  rw [bound,List.range_add,run_append,ran]
  exact idle

/-- The executable runner observes a prefix of the same scheduler step.
    Its final bank receipt projection does not change the returned frame or memory. -/
theorem executed_prefix (done : Scheduler.execute p root args grants cfg policy fuel memory = .ok out) :
    let (banks,start) := Scheduler.privateBanks {protocols := grants.shared,memory}
      (System.initial args.size).toArray root.decl.locals.length
    ∃ count ≤ fuel, ∃ last w, run p cfg policy (.active {frame := Machine.frame root args,held := grants.initial 17,banks})
      start (List.range count) = .ok (.returned out.stop out.held last,w) ∧ w.memory = out.memory ∧ w.protocols = out.protocols := by
  obtain ⟨stop,held,banks,w,ran,rfl⟩ := executed_iff.mp done
  exact ⟨fuel,Nat.le_refl fuel,banks,w,ran,rfl,rfl⟩

theorem executed_state (done : Scheduler.execute p root args grants cfg policy fuel memory = .ok out) :
    let (banks,start) := Scheduler.privateBanks {protocols := grants.shared,memory}
      (System.initial args.size).toArray root.decl.locals.length
    ∃ ticks last w, run p cfg policy (.active {frame := Machine.frame root args,held := grants.initial 17,banks})
      start ticks = .ok (.returned out.stop out.held last,w) ∧ w.memory = out.memory ∧ w.protocols = out.protocols := by
  obtain ⟨n,_,last,w,ran,same⟩ := executed_prefix done
  exact ⟨List.range n,last,w,ran,same⟩

theorem executed (done : Scheduler.execute p root args grants cfg policy fuel memory = .ok out) :
    let (banks,start) := Scheduler.privateBanks {protocols := grants.shared,memory}
      (System.initial args.size).toArray root.decl.locals.length
    ∃ ticks last w, run p cfg policy (.active {frame := Machine.frame root args,held := grants.initial 17,banks})
      start ticks = .ok (.returned out.stop out.held last,w) ∧ w.memory = out.memory := by
  obtain ⟨ticks,last,w,ran,mem,_⟩ := executed_state done
  exact ⟨ticks,last,w,ran,mem⟩

/-- The built-in scheduler and arbitrary schedules have the same
    ownership guarantee whenever they reach an ordinary exit. -/
theorem execute (cert : FrameOccupancy.Composition.Certificate source p name)
    (resolved : p.findProc? name = some root) (proof : Protected p)
    (inputs : FrameOccupancy.Composition.Inputs p.records root.decl args)
    (done : Scheduler.execute p root args grants cfg policy fuel memory = .ok out)
    (exit : out.stop = .returned ok slots) :
    FrameOccupancy.Composition.Returned root.decl args ok slots ∧
      ∀ i : Fin root.decl.args.length, descriptor root i.val = true → slots[i.val]? = args[i.val]? := by
  obtain ⟨_,_,_,ran,_⟩ := executed done
  rw [exit] at ran
  exact returned cert resolved proof inputs ran

end Vive.Core.Reference.Interleaving.Schedule
