-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Availability.Frames
import Vive.Core.Typing.Traversal

/-! Only whole window slots can be rebased during retirement, which preserves their occupancy. -/
namespace ViveProofs.Optimization.Naming.Availability
open Vive.Core SSA SSA.Builder
open Vive.Core.Typing

def Whole (s : SlotState) := (s matches .partitioned ..) = false

def Windows (g : Env) (f : Frame) := ∀ i, (g.ty i).isWindow → Whole f[i]!

private theorem whole (h : occupied v) : Whole v := by cases v <;> first | rfl | contradiction

theorem Windows.entry (g : Env) : Windows g (Vive.Core.Typing.entry g) := by
  intro i _
  simp only [Vive.Core.Typing.entry,getElem!_def,Array.getElem?_mapIdx]
  cases g.slots[i]?
  · rfl
  rename_i s
  change Whole (if s.live then (g.roots i).elim .live .loan else .vacant)
  cases s.live <;> cases g.roots i <;> rfl

theorem Windows.join (h : Windows g a) (width : a.size = slots.size) (ok : Check.joinLive slots a b = .ok out) :
    Windows g (out.getD a) := by
  obtain ⟨size,_,chosen⟩ := Check.joinLive_selected width ok
  intro i window
  by_cases hi : i < slots.size
  · rcases Check.Join.new_choice (chosen i hi) with eq | eq | read
    · rw [eq]; exact h _ window
    · rw [eq]; rfl
    generalize (out.getD a)[i]! = cell at read ⊢
    cases cell <;> first | rfl | contradiction
  rw [getElem!_neg _ i (by omega)]
  rfl

private theorem promoted (s : Frame) (i : Nat) :
    (Whole s[i]! → Whole (promote s ending i)) ∧ occupied (promote s ending i) = mark s i := by
  have same : s[i]?.getD .vacant = s[i]! := by simp [getElem!_def]; cases s[i]? <;> rfl
  simp only [promote,WindowOrigins.update,same,mark]
  split
  · rename_i nested
    simp only [WindowOrigins.active,WindowOrigins.parents,same] at nested
    have present : occupied s[i]! := by
      have valid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp nested).1).2
      generalize s[i]! = place at *
      cases place <;> first | rfl | contradiction
    cases WindowOrigins.sources s ending i with
    | nil => exact ⟨fun _ => rfl,present.symm⟩
    | cons head tail => cases tail <;> exact ⟨fun _ => rfl,present.symm⟩
  exact ⟨id,rfl⟩

theorem Windows.retire (h : Windows g f) (op : Vive.Core.Op) :
    Windows g (Vive.Core.Typing.retire g f op) ∧ mark (Vive.Core.Typing.retire g f op) = mark f := by
  have both (i : Nat) : ((g.ty i).isWindow → Whole (Vive.Core.Typing.retire g f op)[i]!) ∧
      mark (Vive.Core.Typing.retire g f op) i = mark f i := by
    rcases retire_at g f op i with eq | ⟨mem,hit⟩
    · simp only [mark,getElem!_def,eq]
      exact ⟨fun w => by simpa only [getElem!_def] using h i w,trivial⟩
    obtain ⟨wh,eq⟩ := promoted (ending:=endingSlots op) f i
    have after : (Vive.Core.Typing.retire g f op)[i]! = promote f (endingSlots op) i := by simp [getElem!_def,hit]
    exact ⟨fun w => after.symm ▸ wh (h i w),by simpa only [mark,after] using eq⟩
  exact ⟨fun i => (both i).1,funext fun i => (both i).2⟩

private theorem take (member : (.take,i) ∈ (operands op).1) (w : (g.ty i).isWindow) : Whole (takeState g f op) := by
  by_cases h : ∃ j ids, op = .unpack j ids
  · obtain ⟨j,ids,rfl⟩ := h
    have eq : i = j := by simpa [Traversal.unpacking] using member
    subst i
    apply Bool.eq_false_iff.mpr
    intro claims
    exact Bool.noConfusion (w.symm.trans (takeState_partition claims))
  rw [takeState_vacant (fun j ids eq => h ⟨j,ids,eq⟩)]
  rfl

private theorem received (hit : capture g q args i s b = some v) : Whole v := by
  unfold capture at hit
  repeat' split at hit
  all_goals cases hit <;> first | rfl | (unfold issued; split <;> rfl)

theorem Windows.result (h : Windows g f) (op : Vive.Core.Op) : Windows g (Vive.Core.Typing.result g f op side) := by
  intro i window
  rcases result_at g f op side i with eq | ⟨v,hit,set⟩
  · simpa [getElem!_def,eq] using h i window
  simp only [getElem!_def,hit]
  clear hit
  cases set with
  | called _ held => exact received held
  | cleanup | clear => rfl
  | write _ => exact whole (writeState_occupied _ _ _)
  | take mem => exact take mem window

end ViveProofs.Optimization.Naming.Availability
