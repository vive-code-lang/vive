-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Iteration.Words
import ViveProofs.Renderer.Views.Iteration.Slots
import ViveProofs.Renderer.Views.Ordinal.Regions

/-! On the physical latch the unsigned lap advances by one and
    every memo adds its declared step. This operation realizes the
    next source ordinal while preserving the ordinary C objects. -/
namespace ViveProofs.Renderer.Views.Iteration
open Vive Core Reference Native.ViewC.Ordinal Native.ViewC.Iteration
open Renderer.Views.Ordinal (Running)
open C.Views.Iteration (Increment)
open C.Views.Control (Attached)
variable {op : Increment} {q : CheckedProc} {w : C.Views.Worker}

theorem tick (h : Declared vars xs ys) (deltas : op.deltas = C.Views.Iteration.steps xs)
    (held : Installed cs vars.length (frame ys s i k)) (width : vars.length ≤ cs.size) :
    ∃ out, op.run vars cs = some (op.target,out) ∧ Motion.Retains vars cs out ∧
      Installed out vars.length (frame ys s (i+1) k) := by
  have size : (C.Views.Iteration.steps xs).length = (frame ys s i k).length := by
    simp [C.Views.Iteration.steps,frame,fields,length h]
  rw [Increment.run,deltas,held.plus size,increment h]
  exact ⟨_,rfl,install width _⟩

theorem repeat_ (old : Running q w policy loc pc s cs) (here : Attached w loc pc)
    (fetch : w.fetch loc = some (.increment op)) (step : RawStep q policy pc s nxt t)
    (width : w.vars.length ≤ cs.size) (ran : op.run w.vars cs = some (op.target,out)) :
    Running q w policy op.target nxt t out := by
  intro r mem there valid
  rcases Ordinal.fence_ r fetch (.head _) mem with ⟨_,bad,_⟩ | ⟨prior,stay⟩
  · cases h : r.cells <;> rw [h] at bad <;> contradiction
  · have avail := Ordinal.incoming step
    obtain ⟨entry,i,x,y,k,size,open_,path,held⟩ := old r prior here avail
    refine ⟨entry,_,x,y,k,size,open_,.edge path (Ordinal.index here.marked prior avail) (Ordinal.index there.marked mem valid) step,?_⟩
    intro active
    obtain ⟨ms,cells⟩ := Option.isSome_iff_exists.mp active
    simp only [inside,cells,Bool.and_eq_true,beq_iff_eq] at stay
    have back : nxt = r.head := r.belongs nxt (List.mem_range.mpr valid) (r.assigned.trans (stay.1.symm.trans there.marked))
    obtain ⟨cs',go,_,saved⟩ := tick r.declared (by simpa [cells] using stay.2) (held active) width
    cases (Prod.mk.inj (Option.some.inj (go.symm.trans ran))).2
    simpa [Ordinal.progress,back] using saved

theorem activated {o : C.Views.Iteration.Opening} (here : Attached w loc pc) (size : q.decl.slots.length ≤ s.size)
    (fetch : w.fetch loc = some (.opening o)) (edge : dst ∈ (C.Views.Block.opening o).targets)
    (on : ∀ r : Region q w, r.gate = o.gate → r.cells = some o.locals → dst = r.gate.yes →
      ∃ x y k, Ordinal.Opened r.spec s x y k ∧ Ordinal.Cells r s 0 k cs) :
    Running q w policy dst pc s cs := by
  intro r mem _ valid
  rcases Ordinal.fence_ r fetch edge mem with ⟨start,gate,taken⟩ | ⟨_,bad⟩
  · have head := r.belongs pc (List.mem_range.mpr valid) (start ▸ here.marked)
    cases h : r.cells <;> rw [h] at gate
    · contradiction
    · have same := C.Views.Block.opening.inj gate
      have inputs := congrArg C.Views.Iteration.Opening.gate same
      have vars := congrArg C.Views.Iteration.Opening.locals same
      obtain ⟨x,y,k,ok,valid⟩ := on r inputs.symm (by rw [h,vars]) taken
      exact ⟨s,0,x,y,k,size,ok,head.symm ▸ .enter,valid⟩
  · cases h : r.cells <;> rw [h] at bad <;> contradiction

end ViveProofs.Renderer.Views.Iteration
