-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Kernel
import Vive.C.Views.Worker.Passage

/-! The acyclic element reader evaluates the same assignment and
    branch expressions as the full C worker. Each visited label
    contributes one internal transition on any caller stack. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Program C.Views.Mapping
variable {w : Worker} {get : Resolver} {cs : List Saved}
variable {x : Slots} {heap : Heap}

def returning (result : Option (Bool × Slots)) (heap : Heap) (cs : List Saved) :=
  match result with
  | none => Next.undefined
  | some (ok,x) => leave ok x heap cs

private theorem assignment (hit : w.fetch l = some (.assign p e dst)) :
    advance get w ⟨l,x,heap⟩ cs = (compute w.vars x p e).elim .undefined (fun s => .go w ⟨dst,s,heap⟩ cs) := by
  cases read : value (lookup w.vars x) e with
  | none => simp [advance,ordinary,C.Views.step,Block.eval,hit,compute,read]
  | some v =>
    cases put : putWord w.vars x p v <;> simp [advance,ordinary,C.Views.step,Block.eval,hit,compute,read,put]

private theorem decision (hit : w.fetch l = some (.branch e yes no)) :
    advance get w ⟨l,x,heap⟩ cs = (test (lookup w.vars x) e).elim .undefined (fun ok => .go w ⟨if ok then yes else no,x,heap⟩ cs) := by
  cases read : test (lookup w.vars x) e <;> simp [advance,ordinary,C.Views.step,Block.eval,hit,read]

theorem path (shape : Fits w l tree) (x : Slots) :
    Passage get Packed.portable (tree.apply w.vars x).steps (.go w ⟨l,x,heap⟩ cs)
      (returning (tree.apply w.vars x).result heap cs) := by
  induction shape generalizing x with
  | ret hit =>
    refine .step (by intro _ h; rw [hit] at h; cases h) ?_
    simp [advance,ordinary,C.Views.step,Block.eval,hit,returning,Tree.apply]
    exact .done
  | jump hit tail ih =>
    refine .step (by intro _ h; rw [hit] at h; cases h) ?_
    simpa [advance,ordinary,C.Views.step,Block.eval,hit,Tree.apply,Timed.next] using ih x
  | @assign l p e dst sub hit _ ih =>
    have local_ : ClosedAt get w l := by intro _ h; rw [hit] at h; cases h
    cases value : compute w.vars x p e <;> simp only [Tree.apply,value,Timed.next,Timed.invalid]
    · refine .step local_ ?_
      rw [assignment hit,value]
      exact .done
    · refine .step local_ ?_
      rw [assignment hit,value]
      exact ih _
  | @branch l e yes no a b hit _ _ il ir =>
    have local_ : ClosedAt get w l := by intro _ h; rw [hit] at h; cases h
    cases v : test (lookup w.vars x) e with
    | none =>
      simp only [Tree.apply,v,Timed.invalid]
      refine .step local_ ?_
      rw [decision hit,v]
      exact .done
    | some ok =>
      cases ok <;> simp only [Tree.apply,v,Timed.next] <;> refine .step local_ ?_ <;> rw [decision hit,v]
      · exact ir x
      · exact il x

theorem invoked (k : Kernel) : Passage get Packed.portable (k.invoke word cap).steps
    (.go k.worker (initial k.worker (arguments word cap) heap) cs)
    (returning (k.invoke word cap).result heap cs) := path k.route _

end ViveProofs.Renderer.Views.Mapping
