-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Managed.Symbolic.Transition
import Vive.C.Objects.Managed.Decode

namespace Vive.C.Objects.Managed.Symbolic
open Service.Body
open Service.Body.Objects
open Vive.C.Storage (Types Location Data)

def final (e : Env) (s : Worker.Final) := {s with world := fill e s.world}

theorem finished (x : S) : Worker.done (state e x) = (Worker.done x).map (final e) := by
  rcases x with ⟨s,n⟩
  cases s <;> rfl

/-- Check that every caller cell has a concrete representation at return. -/
def frozen (w : World) := w.cells.all (fun v => !(v matches some (.parameter _)))

theorem materialized (h : frozen w) : fill e w = w := by
  have same : cells e w.cells = w.cells := by
    apply Array.ext
    · exact width
    intro i hi hj
    have ok := Array.all_eq_true.mp h _ hj
    simp only [cells,Array.getElem_map]
    cases c : w.cells[i] with
    | none => rfl
    | some x =>
      rw [c] at ok
      cases x <;> first | rfl | contradiction
  simp [fill,same]

def value (s : Worker.Start) (fuel : Nat) (raw : Worker.Final) := (Worker.receive s fuel raw).map Worker.Receipt.output

def result (s : Worker.Start) (fuel : Nat) (raw : Worker.Final) := if frozen raw.world then value s fuel raw else none

theorem view : Worker.observe (start e s) raw n = Worker.observe s raw n := rfl

private def observed (raw : Worker.Final) (info : Option Contents × List Nat) : Option Output :=
  let (x,ids) := info
  let out : Output := ⟨x,raw.attempts,Worker.held raw.world⟩
  if Worker.accounts raw.world ids ∧ out.held = out.credits ∧ raw.code = (if x.isSome then 1 else 0) then some out else none

private theorem observe_data : value s n raw = (Worker.observe s raw n).bind (observed raw) := by
  unfold value Worker.receive
  split <;> simp [observed, *]

theorem payload : value (start e s) n raw = value s n raw := by rw [observe_data,observe_data,view]

theorem reports (raw : Worker.Final) : Through id (result s n raw) (value (start e s) n (final e raw)) := by
  unfold result
  split
  · rename_i h
    simp only [final,materialized h,payload]
    exact Through.refl
  · exact Through.failed

def program (cut : Nat) (defs : Definitions) (s : Worker.Start) (fuel : Nat) : Tree Output :=
  (explore (step cut defs) Worker.done fuel (some (.active s.active,0))).observe (result s fuel)

/-- Universally specialize the worker's raw C control and allocation
    tree. The concrete run starts with ordinary parameter objects. -/
theorem all (above : Above cut e) (ok : (program cut defs s fuel).complete) :
    Worker.program defs (start e s) fuel = program cut defs s fuel := by
  have ready : Through (state e) (some (.active s.active,0)) (some (.active (start e s).active,0)) := by
    apply Through.returns
    rfl
  exact transfer finished (aligned above) reports ready ok

def inputEnv (x : UInt64) : Env := fun _ => x

structure Range (defs : Definitions) (name : String) (cut fuel : Nat) where
  initial : Worker.Start
  bound : Worker.enter defs name [.parameter 0] = some initial
  results : Tree Output
  checked : program cut defs initial fuel = results
  complete : results.complete

theorem Range.entered (c : Range defs name cut fuel) (x : UInt64) :
    Worker.start defs name [x] = some (start (inputEnv x) c.initial) := by
  have go := enter (defs:=defs) (name:=name) (e:=inputEnv x) [.parameter 0] c.bound
  simpa only [Worker.start,List.map_cons,List.map_nil,materialize,inputEnv] using go

theorem Range.runs (c : Range defs name cut fuel) (above : cut ≤ x.toNat) :
    Worker.program defs (start (inputEnv x) c.initial) fuel = c.results := by
  rw [←c.checked]
  exact all (fun _ => above) (c.checked.symm ▸ c.complete)

def inspect (defs : Definitions) (name : String) (cut fuel : Nat) : Option (Range defs name cut fuel) :=
  match h : Worker.enter defs name [.parameter 0] with
  | none => none
  | some s =>
    let result := program cut defs s fuel
    if c : result.complete then some ⟨s,h,result,rfl,c⟩ else none

end Vive.C.Objects.Managed.Symbolic
