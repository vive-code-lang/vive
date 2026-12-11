-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Arguments

/-! The native call planner preserves the first window at every ordinal and
    the exact set of sibling starts that supply a prefix bounds check. -/
namespace Vive.Core.Native.CallWindows

private theorem starts_contains (xs : List Nat) (ws : List CallWindow) (i : Nat) (start : Arg) :
    (starts xs.toArray ws).contains (i,start) =
      ws.any (fun w => xs[w.position]? == some i && w.start == start && w.start != .lit 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [starts,Std.HashSet.contains_ofList,List.contains_iff_mem,List.mem_filterMap,
    List.any_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
  constructor
  · rintro ⟨w,member,hit⟩
    by_cases zero : w.start = .lit 0
    · simp [zero] at hit
    simp [zero] at hit
    obtain ⟨_,slot,rfl,bound⟩ := hit
    exact ⟨w,member,⟨slot,bound⟩,zero⟩
  · rintro ⟨w,member,⟨slot,rfl⟩,nonzero⟩
    exact ⟨w,member,by simp [slot,nonzero]⟩

private theorem needsGuard_eq (xs : List Nat) (ws : List CallWindow) (many : Bool) (w : CallWindow) :
    needsGuard xs.toArray ws (if many then some (starts xs.toArray ws) else none) w = w.needsBounds xs ws := by
  by_cases zero : w.start = .lit 0
  · cases slot : xs[w.position]? <;> cases many <;>
      simp [needsGuard,CallRange.needsBounds,slot,zero,starts_contains,Bool.and_comm,Bool.and_left_comm,Bool.and_assoc]
  · simp [needsGuard,CallRange.needsBounds,zero]

private theorem indexed_get (ws : List CallWindow) (guard : CallWindow → Bool) (inside : pos < n) :
    (byPosition n ws guard).size = n ∧
    (byPosition n ws guard)[pos]?.join = (ws.find? (·.position == pos)).map (fun w => (w,guard w)) := by
  induction ws with
  | nil => simp [byPosition,inside]
  | cons w rest ih =>
    rw [byPosition,List.foldr_cons,← byPosition]
    by_cases atPos : w.position = pos
    · simp [List.find?_cons,Array.getElem?_setIfInBounds,atPos,inside,ih.1]
    · simpa [List.find?_cons,atPos] using ih

theorem get_eq (xs : List Nat) (ws : List CallWindow) (inside : pos < xs.length) :
    (prepare xs ws).get? pos =
    (ws.find? (·.position == pos)).map (fun w => (w,w.needsBounds xs ws)) := by
  cases ws with
  | nil => rfl
  | cons w rest =>
    cases rest with
    | nil =>
      have guard : w.needsBounds xs [w] = true := by
        by_cases zero : w.start = .lit 0 <;> cases slot : xs[w.position]? <;>
          simp [CallRange.needsBounds,slot,zero]
      simp only [prepare,get?,List.find?_cons]
      cases (w.position == pos) <;> simp [guard]
    | cons v vs =>
      cases vs with
      | nil =>
        simp only [prepare,get?,List.find?_cons]
        cases (w.position == pos) <;> cases (v.position == pos) <;> rfl
      | cons u us =>
        simp only [prepare,get?,List.size_toArray,(indexed_get _ _ inside).2,needsGuard_eq]

end Vive.Core.Native.CallWindows
