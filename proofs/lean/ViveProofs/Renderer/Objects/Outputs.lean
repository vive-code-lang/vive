-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Run
import Vive.Core.Native.ObjectC.Machine.Packing

namespace ViveProofs.Renderer.Objects
open Vive Core Reference Native ObjectC.Machine
open C.Objects.Machine (Datum)
open Reference.CallInventory (value_eq_join)

/-- Read exactly the public live positions of the target frame. -/
def outputs (q : Proc) (ok : Bool) (s : Cells) : List (Option Datum) :=
  (List.range q.args.length).map fun i => if q.liveOnExit ok q.args[i]! then s[i]?.join else none

def represent (xs : List (Option Value)) := (List.range xs.length).map fun i => xs[i]!.bind (physical i)

theorem observed (ready : Typed.Parameters rs q (q.liveOnExit ok) s) (same : Match ctx base m s t) (pass : ctx.passable q.args.length) :
    outputs q ok t = represent ((List.range q.args.length).map fun i => s[i]!) := by
  simp only [outputs,represent,List.length_map,List.length_range]
  apply List.map_congr_left
  intro i mem
  have lt := List.mem_range.mp mem
  have live := (ready i q.args[i]! (by rw [getElem?_pos q.args i lt,getElem!_pos q.args i lt])).1
  rw [getElem!_pos ((List.range q.args.length).map fun i => s[i]!) i (by simpa using lt),List.getElem_map,List.getElem_range,←live]
  simp only [Function.comp_apply,value_eq_join]
  cases found : s[i]? with
  | none => rfl
  | some x => cases x with
    | none => rfl
    | some v => exact same.physical found (pass _ mem)

variable {result : Nat → Result (Reference.Machine.Stop × Memory)} {q : CheckedProc}

theorem Outcome.done (ok : Outcome p q policy w base result tgt) (ran : result 0 = .ok (out,m)) :
    ∃ flag s values, out = .returned flag s ∧ tgt = .returned flag values m.regions ∧
      Typed.Parameters p.records q.decl (q.decl.liveOnExit flag) s ∧ Match (scope q p.records w) base m s values := by
  cases tgt with
  | undefined | fault => contradiction
  | running f =>
    obtain ⟨_,_,_,_,_,_,more⟩ := ok
    rw [more 0] at ran
    cases ran
  | returned flag vals heap =>
    obtain ⟨s',m',more,rfl,typed,match_⟩ := ok
    cases (more 0).symm.trans ran
    exact ⟨_,_,_,rfl,rfl,typed,match_⟩

end ViveProofs.Renderer.Objects
