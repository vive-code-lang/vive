-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Group.Routing
import Vive.Core.Reference.WorkerExecution

namespace Vive.Core.Native.ObjectC.Group
open Reference
variable {f g : Member p u} {inv : C.Objects.Group.Invocation} {xs : List Nat} {ws : List CallWindow} {needed : Machine.Requirements} {y n : Nat}
variable (e : Edge f g needed inv xs ws y n) {s : Slots} {a : Argument} {j : Nat}

theorem Edge.values (pos : e.plan[j]? = some a) (win : a.window = some (w,test))
    (ready : ∀ b ∈ ws, WindowInputs s xs b) :
    ∃ v i n, readByteView s a.slot = .ok v ∧ readArg s w.start = .ok i ∧ readArg s w.count = .ok n := by
  obtain ⟨mem,rfl,_⟩ := e.input.window pos win
  have eq : xs[w.position]! = a.slot := by simp [List.getElem!_eq_getElem?_getD,(e.input.place _ _ pos).1]
  rw [←eq]
  exact (ready w mem).2

theorem Edge.accepts (pos : e.plan[j]? = some a) (win : a.window = some (w,test))
    (unique : (ws.map (·.position)).Nodup) (ready : ∀ b ∈ ws, WindowInputs s xs b)
    (valid : Transfers.Guards s e.plan) : Transfers.fits s a.slot w := by
  obtain ⟨mem,rfl,_⟩ := e.input.window pos win
  have eq : xs[w.position]! = a.slot := by simp [List.getElem!_eq_getElem?_getD,(e.input.place _ _ pos).1]
  rw [←eq]
  exact e.input.allFit valid unique ready w mem

theorem Edge.size : e.plan.length = g.worker.worker.params.length :=
  e.input.size.trans (e.arity.trans g.layout.2.1)

theorem Edge.fit (pos : e.plan[j]? = some a) : fits f g needed j a :=
  e.kinds (a,j) (List.mem_zipIdx_iff_getElem?.mpr pos)

theorem Edge.window (pos : e.plan[j]? = some a) (win : a.window = some (w,test)) :
    let ctx := f.scope needed
    ctx.kind a.slot = .view 1 ∧ ∃ t, (route ctx a).window = some t ∧
      ctx.home a.slot = some t.parent ∧ ctx.words.arg w.start = some t.start ∧ ctx.words.arg w.count = some t.count := by
  obtain ⟨kind,has⟩ := (show (f.scope needed).kind a.slot = .view 1 ∧ (literal (f.scope needed) a.slot w).isSome by
    simpa [availableWindow,win] using (e.fit pos).2.2.1)
  obtain ⟨t,lit⟩ := Option.isSome_iff_exists.mp has
  refine ⟨kind,t,by simp [route,win,lit],?_⟩
  obtain ⟨_,home,rest⟩ := Option.bind_eq_some.mp lit
  obtain ⟨_,start,rest⟩ := Option.bind_eq_some.mp rest
  obtain ⟨_,count,v⟩ := Option.bind_eq_some.mp rest
  cases Option.some.inj v
  exact ⟨home,start,count⟩

theorem Edge.retains (hist : Reference.History p policy g.proc (entrySlots g.proc (Transfers.enter s e.plan)) pc out) :
    Transfers.Holds (Transfers.demands xs e.plan) (Transfers.enter s e.plan) out := by
  apply e.retention.returned g.found _ (Provider.History.lift hist)
  intro k hk
  have take : (g.key.1,k) ∈ e.retention.claims := e.retention.seed (List.mem_map_of_mem hk)
  obtain ⟨⟨a,j⟩,place,val⟩ := List.mem_filterMap.mp hk
  change (if Transfers.Needs xs a j then some j else none) = some k at val
  have eq : j = k := by split at val <;> first | exact Option.some.inj val | contradiction
  subst j
  have inside := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp place)).1
  exact ⟨by simpa [Transfers.enter] using inside,take⟩

end Vive.Core.Native.ObjectC.Group
