-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Transfers.Layout
import Vive.Core.Reference.Preparation

namespace Vive.Core.Native
namespace Transfers
open Reference

/-- The emitted check tests the count before subtracting it from the
    length, so no unsigned addition or subtraction can wrap. -/
def fits (s : Slots) (slot : Nat) (w : CallWindow) : Prop :=
  ∃ v i n, readByteView s slot = .ok v ∧ readArg s w.start = .ok i ∧ readArg s w.count = .ok n ∧
    n.toNat ≤ v.length ∧ i.toNat ≤ v.length - n.toNat

def Guards (s : Slots) (plan : List Argument) : Prop :=
  ∀ a ∈ plan, ∀ w, a.window = some (w,true) → fits s a.slot w

/-- Removing a prefix check requires a checked sibling on the same
    parent whose start is exactly the prefix's length. -/
private theorem prefixBound {w : CallWindow} (skip : w.needsBounds xs ws = false)
    (tested : ∀ b ∈ ws, b.needsBounds xs ws → fits s xs[b.position]! b) :
    fits s xs[w.position]! w := by
  unfold CallRange.needsBounds at skip
  split at skip
  · contradiction
  rename_i zero
  have start : w.start = .lit 0 := by simpa using zero
  split at skip
  · contradiction
  rename_i parent match_
  simp only [Bool.not_eq_false',List.any_eq_true] at skip
  obtain ⟨other,used,sibling⟩ := skip
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at sibling
  obtain ⟨v,i,n,view,read,count,inside⟩ := tested other used (by simp [CallRange.needsBounds,sibling.2])
  have eq : xs[w.position]! = xs[other.position]! := by
    simp [List.getElem!_eq_getElem?_getD,match_,sibling.1.1]
  refine ⟨v,0,i,eq ▸ view,by simp [readArg,start,pure,Except.pure],sibling.1.2 ▸ read,?_,by simp⟩
  omega

theorem Layout.allFit (shape : Layout xs ws plan) (guards : Guards s plan)
    (unique : (ws.map (·.position)).Nodup) (ready : ∀ w ∈ ws, WindowInputs s xs w) :
    ∀ w ∈ ws, fits s xs[w.position]! w := by
  have checked : ∀ b ∈ ws, b.needsBounds xs ws → fits s xs[b.position]! b := by
    intro b h need
    obtain ⟨a,member,parent,window⟩ := shape.cover unique h (ready b h).1
    rw [need] at window
    exact parent ▸ guards a member _ window
  intro w hit
  cases guard : w.needsBounds xs ws with
  | true => exact checked w hit guard
  | false => exact prefixBound guard checked

/-- Interpret the descriptor selected by the C ABI. Empty windows retain
    the original pointer, even at the parent's end. -/
def read (s : Slots) (a : Argument) : Option Value := do
  let some (w,_) := a.window | s[a.slot]!
  let v ← (readByteView s a.slot).toOption
  let i ← (readArg s w.start).toOption
  let n ← (readArg s w.count).toOption
  return .byteView {v with start := if n.toNat = 0 then v.start else v.start + i.toNat, length := n.toNat}

def enter (s : Slots) (plan : List Argument) := (plan.map (read s)).toArray

private theorem Layout.selected {j : Nat} (shape : Layout xs ws plan) (unique : (ws.map (·.position)).Nodup)
    (ready : ∀ w ∈ ws, WindowInputs s xs w) (ran : prepareCall s xs ws = .ok (some (actual,parents)))
    (arg : plan[j]? = some a) :
    read s a = actual[j]! ∧ (∀ w g, a.window = some (w,g) → fits s a.slot w) := by
  obtain ⟨slot,_⟩ := shape.place _ _ arg
  cases window : a.window with
  | none =>
    have eq := (prepare_plain ran (shape.plain arg window)).1
    simp only [List.getElem?_toArray,List.getElem?_map,slot,Option.map_some] at eq
    simp [read,window,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,eq]
  | some entry =>
    obtain ⟨w,guard⟩ := entry
    obtain ⟨hit,rfl,_⟩ := shape.window arg window
    rcases prepare_exact ws ready unique with no | ⟨_,_,yes,children⟩
    · rw [no] at ran; cases ran
    cases Except.ok.inj (yes.symm.trans ran)
    obtain ⟨_,view,_,_,readView,_⟩ := ready w hit
    obtain ⟨v,child,parent,got,i,n,start,count,narrow⟩ := children w hit
    have same : v = view := by
      have eq := parent.symm.trans (readByteView_iff.mp readView)
      cases eq; rfl
    subst v
    have src : xs[w.position]! = a.slot := by simp [List.getElem!_eq_getElem?_getD,slot]
    rw [src] at readView
    unfold ByteView.window at narrow
    split at narrow
    · contradiction
    rename_i fit
    cases Option.some.inj narrow
    constructor
    · simp [read,window,readView,start,count,got,Except.toOption]
    · intro w' g' load
      cases load
      exact ⟨view,i,n,readView,start,count,by omega,by omega⟩

/-- The selected guards are sufficient and necessary for dispatch. The
    vector of symbolic C operands is precisely the Reference argument prefix. -/
theorem Layout.enter (shape : Layout xs ws plan) (unique : (ws.map (·.position)).Nodup)
    (ready : ∀ w ∈ ws, WindowInputs s xs w) :
    Guards s plan ↔ ∃ parents, prepareCall s xs ws = .ok (some (enter s plan,parents)) := by
  constructor
  · intro all
    obtain ⟨actual,parents,ran⟩ := prepare_fits ws (s := s) (xs := xs) (by
      intro w hit
      obtain ⟨v,i,n,view,start,count,room,fit⟩ := shape.allFit all unique ready w hit
      exact ⟨v,i,n,view,start,count,by omega⟩)
    have eq : Transfers.enter s plan = actual := by
      apply Array.ext (by simp [Transfers.enter,shape.size,prepare_size ran])
      intro j inside valid
      have pos : j < plan.length := by simpa [Transfers.enter] using inside
      have h := (shape.selected unique ready ran (getElem?_pos plan _ pos)).1
      simpa [Transfers.enter,getElem!_pos actual j valid] using h
    exact ⟨parents,eq ▸ ran⟩
  · rintro ⟨_,ran⟩ a used w guard
    obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp used
    exact (shape.selected unique ready ran at_).2 _ _ guard

theorem Layout.reject (shape : Layout xs ws plan) (unique : (ws.map (·.position)).Nodup)
    (ready : ∀ w ∈ ws, WindowInputs s xs w) :
    ¬Guards s plan ↔ prepareCall s xs ws = .ok none := by
  constructor
  · intro bad
    rcases prepare_exact ws ready unique with no | ⟨_,_,ran,_⟩
    · exact no
    exfalso
    apply bad
    intro a used w guard
    obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp used
    exact (shape.selected unique ready ran at_).2 _ _ guard
  · intro no all
    obtain ⟨_,ran⟩ := (shape.enter unique ready).mp all
    rw [no] at ran; cases ran

end Transfers
end Vive.Core.Native
