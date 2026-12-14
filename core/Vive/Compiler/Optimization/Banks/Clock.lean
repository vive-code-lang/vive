-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Execute

/-! A simulation can advance through two source instructions on one
target tick. Compare actual scheduler runs starting at their respective
ticks, including every complete call to the public interpreter. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
open Interleaving.Schedule
abbrev Process := Option (Task × World)
abbrev Rel := Nat → Nat → Process → Process → Prop
variable {p q : Checked} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {s t : Process} {i j : Nat}

def tick (p : Checked) (cfg : Runtime.Service.RunOptions) (policy : RunPolicy) (i : Nat) (s : Process) : Process :=
  s.bind fun e => (Scheduler.step p cfg policy i e.2 e.1).toOption

def walk (p : Checked) (cfg : Runtime.Service.RunOptions) (policy : RunPolicy) (i n : Nat) (s : Process) : Process :=
  s.bind fun e => (run p cfg policy e.1 e.2 (List.range' i n)).toOption

@[simp] private theorem walk_zero : walk p cfg policy i 0 s = s := by cases s <;> rfl

theorem walk_succ : walk p cfg policy i (n+1) s = walk p cfg policy (i+1) n (tick p cfg policy i s) := by
  cases s with
  | none => rfl
  | some e =>
    change (run p cfg policy e.1 e.2 (List.range' i (n+1))).toOption = _
    rw [List.range'_succ,run]
    unfold tick
    simp only [Option.bind]
    cases Scheduler.step p cfg policy i e.2 e.1 <;> rfl

def Leads (p : Checked) (cfg : Runtime.Service.RunOptions) (policy : RunPolicy) (R : Rel) (i j : Nat) (s t : Process) :=
  R (i+1) j (tick p cfg policy i s) t ∨ R (i+2) j (tick p cfg policy (i+1) (tick p cfg policy i s)) t

abbrev Tracks (p q : Checked) (cfg : Runtime.Service.RunOptions) (policy : RunPolicy) (R : Rel) :=
  ∀ {i j s t}, R i j s t → Leads p cfg policy R i (j+1) s (tick q cfg policy j t)

theorem follows (sim : Tracks p q cfg policy R) (ready : R i j s t) (count : Nat) :
    ∃ fuel, count ≤ fuel ∧ fuel ≤ 2*count ∧
      R (i+fuel) (j+count) (walk p cfg policy i fuel s) (walk q cfg policy j count t) := by
  induction count generalizing i j s t with
  | zero => exact ⟨0,by omega,by omega,by simpa⟩
  | succ n ih =>
    rcases sim ready with one|two
    · obtain ⟨k,l,h,paired⟩ := ih one
      refine ⟨k+1,by omega,by omega,?_⟩
      rw [walk_succ,walk_succ,show i+(k+1) = i+1+k by omega,show j+(n+1) = j+1+n by omega]
      exact paired
    · obtain ⟨k,l,h,paired⟩ := ih two
      refine ⟨k+2,by omega,by omega,?_⟩
      rw [walk_succ,walk_succ,walk_succ,show i+(k+2) = i+2+k by omega,show j+(n+1) = j+1+n by omega]
      exact paired

def observe (view : Scheduler.Outcome → α) : Process → Option α
  | some (.returned stop held banks,w) => some (view (report stop held banks w))
  | _ => none

theorem finished {view : Scheduler.Outcome → α} :
    (Scheduler.execute p a args grants cfg policy fuel m).toOption.map view =
      observe view (walk p cfg policy 0 fuel (some (boot a args grants m 17))) := by
  rw [execute_eq]
  unfold walk
  generalize boot a args grants m 17 = h
  obtain ⟨t,w⟩ := h
  dsimp only
  rw [List.range_eq_range']
  simp only [Option.bind]
  cases run p cfg policy t w (List.range' 0 fuel) with
  | error _ => rfl
  | ok out => obtain ⟨task,z⟩ := out; cases task <;> rfl

theorem budgets (sim : Tracks p q cfg policy R)
    (ready : R 0 0 (some (boot a args grants m 17)) (some (boot b args grants m 17)))
    (same : ∀ {i j s t}, R i j s t → observe view s = observe view t) (fuel : Nat) :
    ∃ n, fuel ≤ n ∧ n ≤ 2*fuel ∧ (Scheduler.execute p a args grants cfg policy n m).toOption.map view =
      (Scheduler.execute q b args grants cfg policy fuel m).toOption.map view := by
  obtain ⟨n,lo,hi,h⟩ := follows sim ready fuel
  exact ⟨n,lo,hi,by simpa only [finished] using same h⟩

def Completes (p : Checked) (root : CheckedProc) (args : Slots) (grants : Runtime.Service.Grants)
    (cfg : Runtime.Service.RunOptions) (policy : RunPolicy) (m : Memory) (view : Scheduler.Outcome → α) (answer : α) :=
  ∃ n out, Scheduler.execute p root args grants cfg policy n m = .ok out ∧ view out = answer

theorem completion_iff :
    Completes p a args grants cfg policy m view val ↔
      ∃ n, (Scheduler.execute p a args grants cfg policy n m).toOption.map view = some val := by
  simp [Completes,Option.map_eq_some,Result.toOption_ok]

theorem completion (sim : Tracks p q cfg policy R)
    (ready : R 0 0 (some (boot a args grants m 17)) (some (boot b args grants m 17)))
    (same : ∀ {i j s t}, R i j s t → observe view s = observe view t) :
    Completes p a args grants cfg policy m view val ↔ Completes q b args grants cfg policy m view val := by
  constructor
  · rintro ⟨fuel,out,ran,rfl⟩
    obtain ⟨n,lo,_,paired⟩ := budgets sim ready same fuel
    rw [execute_more ran lo] at paired
    exact completion_iff.mpr ⟨fuel,paired.symm⟩
  · rintro ⟨fuel,out,ran,rfl⟩
    obtain ⟨n,_,_,paired⟩ := budgets sim ready same fuel
    rw [ran] at paired
    exact completion_iff.mpr ⟨n,paired⟩

end Vive.Compiler.Optimization.Banks
