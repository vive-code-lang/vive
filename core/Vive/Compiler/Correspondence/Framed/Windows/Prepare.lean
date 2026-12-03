-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Windows.History

/-! Preflight bounds expressed in terms of the caller's lexical
    coordinate reads. On success each prepared frame position
    receives the exact subview of its named parent. -/
namespace Vive.Compiler.Correspondence.Framed.Windows
open Core Reference
variable {name : String} {slots start : Slots} {b : Binding} {q : CheckedProc} {ws : List CallWindow}
  {args : List Nat} {inv : Framed.Invocation} {seen : Prior}

def Binding.Coordinates (b : Binding) (slots : Slots) (seen : Prior) (parent : ByteView) (first count : UInt64) :=
  readByteView slots b.parent = .ok parent ∧ b.start.valueAt seen = .ok first ∧ b.count.valueAt seen = .ok count

def Binding.Ready (b : Binding) (slots : Slots) (seen : Prior) :=
  ∃ parent first count, b.Coordinates slots seen parent first count

def Binding.Fits (b : Binding) (slots : Slots) (seen : Prior) :=
  ∃ parent first count, b.Coordinates slots seen parent first count ∧ first.toNat + count.toNat ≤ parent.length

def piece (parent : ByteView) (first count : UInt64) : ByteView :=
  ⟨parent.region, if count.toNat = 0 then parent.start else parent.start + first.toNat, count.toNat⟩

def Binding.Passed (b : Binding) (slots : Slots) (seen : Prior) (actual : Slots) :=
  ∃ parent first count, b.Coordinates slots seen parent first count ∧ first.toNat + count.toNat ≤ parent.length ∧
    actual[b.view.position]? = some (some (.byteView (piece parent first count)))

theorem Binding.Passed.fits (received : b.Passed slots seen actual) : b.Fits slots seen := by
  obtain ⟨_,_,_,read_,fit,_⟩ := received
  exact ⟨_,_,_,read_,fit⟩

private theorem heldView (slot : slots[i]! = some (.byteView v)) : readByteView slots i = .ok v := by
  rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] at slot
  unfold readByteView liveAt
  cases h : slots[i]? with
  | none => simp [h] at slot
  | some x =>
    simp only [h,Option.getD_some] at slot
    rw [slot]
    rfl

private theorem piece_done {first count : UInt64} (read_ : ByteView.window parent first.toNat count.toNat = some child) :
    first.toNat + count.toNat ≤ parent.length ∧ piece parent first count = child := by
  unfold ByteView.window at read_
  split at read_
  · contradiction
  · exact ⟨by omega,by simpa [piece] using Option.some.inj read_⟩

namespace Invocation
variable (h : Invocation plan src p q inv name ts args ws policy start slots log xs seen)

include h
theorem index (member : b ∈ xs) : args[b.view.position]? = some b.parent := by
  rw [←h.applies.2.2.1]
  exact (h.layout.2.2.2.2.2 _ member).2.1

private theorem same (member : b ∈ xs) :
    args[b.window.position]! = b.parent ∧
      readArg slots b.window.start = b.start.valueAt seen ∧ readArg slots b.window.count = b.count.valueAt seen := by
  obtain ⟨a,c⟩ := h.history.2 _ member
  exact ⟨by simp [Binding.window,h.index member],a.2.2.2.2,c.2.2.2.2⟩

private theorem position (member : w ∈ inv.windows) : ∃ b ∈ xs, b.window = w := by
  rw [←h.layout.2.2.1] at member
  exact List.mem_map.mp member

theorem passed (ok : prepareCall slots args ws = .ok (some (actual,parents))) :
    ∀ b ∈ xs, b.Passed slots seen actual := by
  have bounds : ∀ w ∈ inv.windows, w.position < args.length := by
    intro w member
    obtain ⟨b,at_,rfl⟩ := h.position member
    exact (List.getElem?_eq_some_iff.mp (h.index at_)).1
  have ready := h.applies.2.2.2.2.trans ok
  rcases prepare_exact inv.windows (preparedInputs ready bounds) h.layout.2.2.2.1 with no|⟨values,_,reply,all⟩
  · rw [ready] at no; cases no
  cases Option.some.inj (Except.ok.inj (reply.symm.trans ready))
  intro b member
  have used : b.window ∈ inv.windows := h.layout.2.2.1 ▸ List.mem_map_of_mem member
  obtain ⟨parent,child,from_,given,first,count,offset,length,slice⟩ := all _ used
  obtain ⟨name_,a,n⟩ := h.same member
  rw [name_] at from_
  rw [a] at offset
  rw [n] at length
  obtain ⟨fit,eq⟩ := piece_done slice
  have inside : b.window.position < actual.size := by rw [prepare_size ok]; exact bounds _ used
  have supply : actual[b.window.position]? = some (some (.byteView child)) := by
    rw [Array.getElem?_eq_getElem inside,←getElem!_pos actual _ inside,given]
  exact ⟨parent,first,count,⟨heldView from_,offset,length⟩,fit,eq.symm ▸ supply⟩

/-- Preparation succeeds exactly when every named parent and
    evaluated coordinate exists and its mathematical range fits. -/
theorem fits_iff :
    (∃ actual parents, prepareCall slots args ws = .ok (some (actual,parents))) ↔
      ∀ b ∈ xs, b.Fits slots seen := by
  constructor
  · rintro ⟨actual,parents,got⟩ b mem
    exact (h.passed got b mem).fits
  · intro fits
    rw [←h.applies.2.2.2.2]
    apply prepare_fits
    intro w mem
    obtain ⟨b,at_,rfl⟩ := h.position mem
    obtain ⟨parent,first,count,⟨src_,offset,len⟩,fit⟩ := fits _ at_
    obtain ⟨owner,left,right⟩ := h.same at_
    exact ⟨parent,first,count,by rwa [owner],left.trans offset,right.trans len,fit⟩

private theorem inputs (ready : ∀ b ∈ xs, b.Ready slots seen) :
    ∀ w ∈ inv.windows, WindowInputs slots args w := by
  intro w mem
  obtain ⟨b,at_,rfl⟩ := h.position mem
  obtain ⟨parent,first,count,src_,offset,len⟩ := ready _ at_
  obtain ⟨owner,left,right⟩ := h.same at_
  exact ⟨(List.getElem?_eq_some_iff.mp (h.index at_)).1,parent,first,count,by rwa [owner],left.trans offset,right.trans len⟩

theorem declined_iff (ready : ∀ b ∈ xs, b.Ready slots seen) :
    prepareCall slots args ws = .ok none ↔
      ∃ b ∈ xs, ∃ parent first count, b.Coordinates slots seen parent first count ∧
        parent.length < first.toNat + count.toNat := by
  constructor
  · intro bad
    apply Classical.byContradiction
    intro no
    have all : ∀ b ∈ xs, b.Fits slots seen := by
      intro b mem
      obtain ⟨v,i,n,ok⟩ := ready b mem
      exact ⟨v,i,n,ok,Nat.le_of_not_gt (fun outside => no ⟨b,mem,v,i,n,ok,outside⟩)⟩
    obtain ⟨_,_,got⟩ := h.fits_iff.mpr all
    rw [bad] at got
    cases got
  · rintro ⟨b,mem,parent,first,count,⟨name_,left,right⟩,outside⟩
    rcases prepare_exact inv.windows (h.inputs ready) h.layout.2.2.2.1 with no|⟨values,parents,ok,_⟩
    · exact h.applies.2.2.2.2.symm.trans no
    · have fits := h.fits_iff.mp ⟨values,parents,h.applies.2.2.2.2.symm.trans ok⟩ b mem
      obtain ⟨_,_,_,⟨same,a,n⟩,inside⟩ := fits
      cases Except.ok.inj (same.symm.trans name_)
      cases Except.ok.inj (a.symm.trans left)
      cases Except.ok.inj (n.symm.trans right)
      exact (Nat.not_le_of_gt outside inside).elim

end Invocation
end Vive.Compiler.Correspondence.Framed.Windows
