-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.State

/-! The optional scalar capture comes from the invariant caller
    argument. Refresh its private temporary before each invocation. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping C.Views.Program
open ByteCopy (Locals board)
variable {find : Resolver} {w : Worker} {p : Plan} {s : Slots} {j : Job} {ks : List Saved}
variable (c : Check find w p) (a : Inputs w s p j) (t : Locals)

def prepare (t : Locals) (cap : Option UInt64) := {t with capture := cap.elim t.capture atom}

def receive (t : Locals) (v : Reply) := {prepare t v.captured with sample := atom v.value}

def bounded (p : Plan) (cap : Option UInt64) :=
  p.guard_.bound.all (fun (_,bound) => cap.any (· ≤ bound))

def Access (p : Plan) (v : Option UInt64) := p.binding.captured.isSome = v.isSome

include a in
theorem accesses : Access p j.cap := by
  have h := a.captured
  unfold Binding.value at h
  unfold Access
  split at h
  · rename_i empty
    simp [empty,←Option.some.inj h]
  · rename_i tmp var provided
    obtain ⟨x,_,eq⟩ := Option.map_eq_some'.mp h
    simp [provided,←eq]

include c a in
theorem refresh : Steps find w s ks p.extra (c.route.label 3) t m
    (c.route.label p.call) (prepare t j.cap) m := by
  have h := a.captured
  have row := c.cap
  unfold Binding.value at h
  unfold C.Views.Mapping.capture at row
  cases cap : p.binding.captured with
  | none =>
    rw [cap] at h
    rw [←Option.some.inj h]
    simp only [Plan.call,Plan.extra,cap,Option.isSome_none,Bool.false_eq_true,ite_false,Nat.add_zero,prepare,Option.elim_none]
    exact .done
  | some pair =>
    obtain ⟨tmp,var⟩ := pair
    rw [cap] at row h
    obtain ⟨key,read,_,_,picked⟩ := row
    obtain ⟨v,found,eq⟩ := Option.map_eq_some'.mp h
    have place : readWord (board w s t) (p.guard_.dst+1) = some v := by
      simpa [readName,read,board,readWord,ByteCopy.before (by have := c.places.args; omega : p.guard_.dst+1 < w.params.length+1)] using found
    have put := ByteCopy.writeCapture key (a.roomCap (by simp [cap])) t v
    have extra : p.extra = 1 := by simp [Plan.extra,cap]
    rw [←eq,extra]
    exact assign picked (integer (Renderer.Views.cell read place)) put

include c a in
theorem keep (present : Access p reply.captured) :
    p.binding.keep w.vars (board w s t) (some reply) = some (board w s (receive t reply)) := by
  have key : word? w.vars (.name p.binding.sample) = some (w.params.length+3) := by
    rw [←c.vars.2.2.2.1]
    exact c.places.sample
  have put := ByteCopy.writeSample key a.room t reply.value
  have row := c.cap
  unfold C.Views.Mapping.capture at row
  cases h : p.binding.captured <;> cases v : reply.captured <;> simp [Access,h,v] at present
  · simp [Binding.keep,board,put,h,receive,prepare,v,atom]
  · rename_i pair value
    obtain ⟨tmp,var⟩ := pair
    rw [h] at row
    have put' := ByteCopy.writeCapture row.1 (a.roomCap (by simp [h])) {t with sample := atom reply.value} value
    simp only [Binding.keep,board,put,Option.bind_eq_bind,Option.some_bind,h,v,receive,prepare,Option.elim_some]
    exact put'

end ViveProofs.Renderer.Views.Mapping
