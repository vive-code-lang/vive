-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Operands
import Vive.Core.IR.ReadTypes

/-! Register allocation leaves actual slots in their original places.
    Only the two coordinates of a call window use renamed values. -/
namespace Vive.Core.Typing.Allocation

private theorem before (r : ReadMap) (ok : windowBefore a n b) :
    windowBefore (r.argument a) (r.argument n) (r.argument b) := by
  unfold windowBefore at *
  rcases Bool.or_eq_true_iff.mp ok with prefix_ | literal
  · obtain ⟨rfl,rfl⟩ := of_decide_eq_true prefix_
    simp [ReadMap.argument]
  · split at literal <;> first | contradiction | exact ok

private theorem apart (r : ReadMap) (ok : windowsApart a b) :
    windowsApart (a.map r.window) (b.map r.window) := by
  have zero (x : CallWindow) (h : x.count = .lit 0) : (r.window x).count = .lit 0 := by
    simp [ReadMap.window,ReadMap.argument,h]
  cases a <;> cases b
  case none.none => contradiction
  case some.none w => exact decide_eq_true (zero w (of_decide_eq_true ok))
  case none.some w => exact decide_eq_true (zero w (of_decide_eq_true ok))
  simp only [windowsApart,Bool.or_eq_true,decide_eq_true_eq,Option.map,ReadMap.window] at ok ⊢
  rcases ok with ((h | h) | h) | h
  · exact .inl (.inl (.inl (by rw [h]; rfl)))
  · exact .inl (.inl (.inr (by rw [h]; rfl)))
  · exact .inl (.inr (before r h))
  · exact .inr (before r h)

private def transfer (r : ReadMap) (a : WindowActual) := {a with window := a.window.map r.window}

private theorem compatible (r : ReadMap) (h : a.compatible b) :
    (transfer r a).compatible (transfer r b) := by
  simp only [WindowActual.compatible,Bool.or_eq_true,Bool.and_eq_true,transfer] at h ⊢
  exact h.imp_right (fun v => ⟨v.1,v.2.imp_right (apart r)⟩)

private theorem find_window (r : ReadMap) (ws : List CallWindow) (n : Nat) :
    (ws.map r.window).find? (·.position == n) = (ws.find? (·.position == n)).map r.window := by
  rw [List.find?_map]; rfl

private theorem active (r : ReadMap) (f : Proc) :
    actuals f ts args (ws.map r.window) = (actuals f ts args ws).map (transfer r) := by
  simp only [actuals,find_window,List.map_map,Function.comp_def,transfer]

theorem application (r : ReadMap) (h : Application g f ts args ws) :
    Application g f ts args (ws.map r.window) := by
  obtain ⟨arity,width,ts_,pos,put,views,fit,pairs⟩ := h
  unfold Application
  rw [active]
  refine ⟨arity,width,ts_,?_,put,?_,?_,?_⟩
  · rw [List.map_map]
    exact pos
  · intro w m
    obtain ⟨v,hit,rfl⟩ := List.mem_map.mp m
    exact views v hit
  · intro a m
    obtain ⟨v,hit,rfl⟩ := List.mem_map.mp m
    obtain ⟨ok,byte⟩ := fit v hit
    exact ⟨ok,by simpa [transfer] using byte⟩
  · exact List.pairwise_map.mpr (List.Pairwise.imp (fun ok => compatible r ok) pairs)

theorem call (r : ReadMap) (h : Shape g (.call n ts args ws)) : Shape g (r.operation (.call n ts args ws)) := by
  rw [r.call]
  obtain ⟨q,hit,app⟩ := h
  exact ⟨q,hit,application r app⟩

end Vive.Core.Typing.Allocation
