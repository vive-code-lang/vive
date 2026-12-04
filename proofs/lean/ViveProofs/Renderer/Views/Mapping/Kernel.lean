-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.Fixed
import ViveProofs.Renderer.Views.Mapping.Invocation

/-! The finite element reader evaluates the same assignment and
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

theorem path (shape : Fits get w l tree) (x : Slots) :
    Passage get Packed.portable (tree.apply w.vars x).steps (.go w ⟨l,x,heap⟩ cs)
      (returning (tree.apply w.vars x).result heap cs) := by
  induction shape generalizing x cs with
  | ret hit =>
    refine .step (by intro _ h; rw [hit] at h; cases h) ?_
    simp [advance,ordinary,C.Views.step,Block.eval,hit,returning,Tree.apply]
    exact .done
  | jump hit tail ih =>
    refine .step (by intro _ h; rw [hit] at h; cases h) ?_
    simpa [advance,ordinary,C.Views.step,Block.eval,hit,Tree.apply,Timed.next] using ih x
  | @assign w dst sub l p e hit _ ih =>
    have local_ : ClosedAt get w l := by intro _ h; rw [hit] at h; cases h
    cases value : compute w.vars x p e <;> simp only [Tree.apply,value,Timed.next,Timed.invalid]
    · refine .step local_ ?_
      rw [assignment hit,value]
      exact .done
    · refine .step local_ ?_
      rw [assignment hit,value]
      exact ih _
  | @branch w yes a no b l e hit _ _ il ir =>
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
  | @fixed w l d last a ready _ ih =>
    have run := Counter.run (find:=get) (m:=heap) (ks:=cs) ready x
    unfold Counter.March at run
    cases h : (d.apply w.vars x).result <;> simp only [Tree.apply,Timed.bind,h,Timed.charge]
    · simpa only [h,Counter.atLabel,Option.elim_none,returning] using run
    · rw [h] at run
      exact run.then_ (ih _)
  | @guard_ w a b l g hit _ _ il ir =>
    have local_ : ClosedAt get w l := by intro _ h; rw [hit] at h; cases h
    cases v : handled g w.vars x with
    | none =>
      simp only [Tree.apply,v,Timed.invalid]
      refine .step local_ ?_
      rw [apply_guard hit,v]
      exact .done
    | some pair =>
      obtain ⟨ok,next⟩ := pair
      cases ok <;> simp only [Tree.apply,v,Timed.next] <;> refine .step local_ ?_ <;> rw [apply_guard hit,v]
      · exact ir _
      · exact il _
  | @call child w left right l site k hit ready target passed _ _ _ ic il ir =>
    have local_ : ClosedAt get w l := by
      intro other h
      cases Block.call.inj (Option.some.inj (hit.symm.trans h))
      simp [target]
    cases load : k.load w.vars x with
    | none =>
      simp only [Tree.apply,load,Timed.invalid]
      refine .step local_ ?_
      rw [enter_target hit ready target passed,load]
      exact .done
    | some args =>
      simp only [Tree.apply,load,Timed.next]
      refine .step local_ ?_
      rw [enter_target hit ready target passed,load,Option.elim_some]
      have sent := ic (cs:=pushing w x k site::cs) args
      cases ret : (child.apply k.worker.vars args).result with
      | none =>
        simpa only [Timed.bind,ret] using sent
      | some pair =>
        obtain ⟨ok,s⟩ := pair
        rw [ret] at sent
        cases ok <;> simp only [Timed.bind,ret,Timed.charge,Bool.false_eq_true,if_false,if_true]
        · exact sent.then_ (ir _)
        · exact sent.then_ (il _)

theorem invoked (k : Kernel get) : Passage get Packed.portable (k.invoke word cap).steps
    (.go k.worker (C.Views.initial k.worker (arguments word cap) heap) cs)
    (returning (k.invoke word cap).result heap cs) := path k.route _

end ViveProofs.Renderer.Views.Mapping
