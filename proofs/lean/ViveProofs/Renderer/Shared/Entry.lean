-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Shared.Entry
import ViveProofs.Renderer.Shared.Stack

/-! Each parameter has its own position in the positional wrapper.
    A pointer parameter names the wrapper object itself, while a
    value parameter names a distinct fresh object. -/
namespace ViveProofs.Renderer.Shared
open Vive.C.Scalar
open Vive.C.Scalar.Shared (Frame entryFrame entryStore byPointer)
variable {a : Adapter} {w : Worker B} {i : Nat} {values : Store}

theorem pointer_bound (ptr : byPointer w i) : i < w.params.length := by
  cases read : w.params[i]? with
  | none => simp [byPointer,read] at ptr
  | some _ => exact (List.getElem?_eq_some_iff.mp read).1

private theorem separate (w : Worker B) : Distinct (entryFrame w) := by
  intro i j eq
  simp only [entryFrame] at eq
  by_cases a : byPointer w i <;> by_cases b : byPointer w j
  all_goals simp only [a,b,Bool.false_eq_true,↓reduceIte] at eq
  · exact eq
  · have := pointer_bound a; omega
  · have := pointer_bound b; omega
  · omega

theorem entry_view (w : Worker B) (values : Store) : (entryFrame w).view (entryStore w values) = values := by
  funext i
  by_cases ptr : byPointer w i
  · simp [Frame.view,entryFrame,entryStore,ptr,pointer_bound ptr]
  · have outside : ¬ w.params.length + i < w.params.length := by omega
    have undo : w.params.length + i - w.params.length = i := by omega
    simp [Frame.view,entryFrame,entryStore,ptr,outside,undo]

private theorem valid_entry (h : Bounded w.vars.length values) : Valid (entryFrame w) (entryStore w values) := by
  refine ⟨separate _,?_⟩
  intro i hi
  change w.params.length + w.vars.length ≤ i at hi
  have pos : ¬ i < w.params.length := by omega
  have past : w.vars.length ≤ i - w.params.length := by omega
  simp [entryStore,pos,h _ past]

theorem activated (bound : Bounded w.vars.length values) :
    Related (entryFrame w) (Shared.activate w values) (.running w ⟨w.entry,values⟩ []) := by
  have link := Related.running (w := w) (current := ⟨w.entry,entryStore w values⟩) (.root (valid_entry bound))
  simpa only [Shared.activate,Frame.project,entry_view] using link

theorem pointed (arg : byPointer w i) (heap : Store) :
    (Frame.root w.params.length).release heap i = (entryFrame w).view heap i := by
  simp [Frame.root,Frame.release,pointer_bound arg,Frame.view,entryFrame,arg]

private theorem matching (call : a.Calls w) :
    ∃ v, w.params[a.inputs.length]? = some v ∧ v.ty = a.result ∧ v.pointer := by
  have at_ := congrArg (fun xs : List (CType × Bool) => xs[a.inputs.length]?) call.2
  have hit : (w.params[a.inputs.length]?).map Variable.mode = some (a.result,true) := by
    simpa [List.getElem?_map] using at_
  obtain ⟨v,read,mode⟩ := Option.map_eq_some'.mp hit
  exact ⟨v,read,Prod.mk.inj mode⟩

theorem result_param (call : a.Calls w) : byPointer w a.inputs.length := by
  obtain ⟨_,read,_,ptr⟩ := matching call
  simp [byPointer,read,ptr]

theorem vacant (call : a.Calls w) (args : xs.length = a.inputs.length) :
    entryStore w (w.storage xs) a.inputs.length = some ⟨a.result,none,true⟩ := by
  obtain ⟨_,read,ty,_⟩ := matching call
  have pos := (List.getElem?_eq_some_iff.mp read).1
  have end_ : xs[a.inputs.length]? = none := List.getElem?_eq_none (by omega)
  rw [entryStore,if_pos pos,Worker.storage,Worker.vars,List.getElem?_append_left pos,read,end_]
  simp [ty]

end ViveProofs.Renderer.Shared
