-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Effects.Knowledge

/-! # Tracking a delegated endpoint in a singleton buffer

    A successful put into an empty buffer stores the given
    value. Taking from that singleton returns its inner name,
    while an empty buffer follows only the refusal edge. -/
namespace Vive.Core.Effects.Control

variable {t : Thread} {s : Reference.Slots} {out : Reference.Effect}

private theorem buffer (h : Matches env t.active.slots s) (ok : Reference.readBuffer s i = .ok (cap,vs)) :
    Known env t.active.slots[i]! (some (.buffer cap vs)) := by
  unfold Reference.readBuffer at ok
  obtain ⟨_,live,step⟩ := Result.bind_ok ok
  have known := h.copy live
  split at step <;> try contradiction
  · cases step; exact known
  · cases step; exact Known.reference.mp known

private theorem vacant (h : Matches env t.active.slots s) (empty_ : t.active.slots[i]! = .empty)
    (ok : Reference.readBuffer s i = .ok (cap,vs)) : vs = #[] := by
  have known := buffer h ok
  rw [empty_] at known
  cases known with
  | empty eq => cases eq; rfl

private theorem single (h : Matches env t.active.slots s) (one_ : t.active.slots[i]! = .one x)
    (ok : Reference.readBuffer s i = .ok (cap,vs)) : ∃ v, vs = #[v] ∧ Known env x (some v) := by
  have known := buffer h ok
  rw [one_] at known
  cases known with
  | one eq item => cases eq; exact ⟨_,rfl,item⟩

def Arrives (env : Handles) (t : Thread) (y z : Nat) (out : Reference.Effect) (choices : List Thread) :=
  ∃ next ∈ choices, next = t.move (if out.ok then y else z) next.active.slots ∧ Matches env next.active.slots out.slots

private theorem init_ (h : Matches env t.active.slots s) (raw : Reference.runOp policy s mem (.init i cap) = .ok out) :
    Arrives env t y z out [t.move y (t.active.slots.set! i .empty),t.move z] := by
  simp only [Reference.runOp] at raw
  obtain ⟨_,_,step⟩ := Result.bind_ok raw
  split at step
  all_goals cases step
  · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,rfl,h⟩
  · exact ⟨_,List.mem_cons_self,rfl,h.set i (.empty rfl)⟩

private theorem put_ (h : Matches env t.active.slots s) (empty_ : t.active.slots[i]! = .empty)
    (raw : Reference.runOp policy s mem (.put i j) = .ok out) :
    Arrives env t y z out [t.move y ((t.active.slots.set! j .opaque).set! i (.one t.active.slots[j]!)),t.move z] := by
  simp only [Reference.runOp] at raw
  obtain ⟨⟨cap,vs⟩,read,step⟩ := Result.bind_ok raw
  have size := vacant h empty_ read
  by_cases full : vs.size ≥ cap <;> simp only [full,↓reduceIte] at step
  · cases step; exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,rfl,h⟩
  cases live : Reference.liveAt s j <;> simp only [live,bind,Except.bind,size] at step
  · contradiction
  cases step
  exact ⟨_,List.mem_cons_self,rfl,(h.set j .hidden).set i (.one rfl (h.copy live))⟩

private theorem release (h : Matches env t.active.slots s) (empty_ : t.active.slots[i]! = .empty)
    (raw : Reference.runOp policy s mem (.releaseEmpty i) = .ok out) :
    Arrives env t y z out [t.move y (t.active.slots.set! i .opaque)] := by
  simp only [Reference.runOp] at raw
  obtain ⟨v,live,rest⟩ := Result.bind_ok raw
  have known := h.copy live
  rw [empty_] at known
  cases known with
  | empty data =>
    split at rest <;> try contradiction
    all_goals cases data
    cases rest
    exact ⟨_,List.mem_cons_self,rfl,h.set _ .hidden⟩

private theorem take_empty (h : Matches env t.active.slots s) (empty_ : t.active.slots[i]! = .empty)
    (raw : Reference.runOp policy s mem (.take i j) = .ok out) : Arrives env t y z out [t.move z] := by
  simp only [Reference.runOp] at raw
  obtain ⟨⟨_,_⟩,read,step⟩ := Result.bind_ok raw
  rw [vacant h empty_ read] at step
  cases step
  exact ⟨_,List.mem_cons_self,rfl,h⟩

private theorem take_one (h : Matches env t.active.slots s) (one_ : t.active.slots[i]! = .one x)
    (raw : Reference.runOp policy s mem (.take i j) = .ok out) :
    Arrives env t y z out [t.move y ((t.active.slots.set! i .empty).set! j x)] := by
  simp only [Reference.runOp] at raw
  obtain ⟨⟨_,_⟩,read,step⟩ := Result.bind_ok raw
  obtain ⟨v,rfl,item⟩ := single h one_ read
  cases step
  exact ⟨_,List.mem_cons_self,rfl,(h.set i (.empty rfl)).set j item⟩

theorem batch_step (h : Matches env t.active.slots s) (yes : batch t op y z = some choices)
    (raw : Reference.runOp policy s mem op = .ok out) : Arrives env t y z out choices := by
  simp only [batch] at yes
  split at yes
  · cases yes; exact init_ h raw
  · split at yes <;> try contradiction
    cases yes
    exact put_ h (by assumption) raw
  · split at yes <;> try contradiction
    cases yes
    exact release h (by assumption) raw
  · split at yes <;> try contradiction
    · cases yes; exact take_empty h (by assumption) raw
    · cases yes; exact take_one h (by assumption) raw
  · contradiction

theorem transfer_step (h : Matches env t.active.slots s) (shape : Shaped op s) (raw : Reference.runOp policy s mem op = .ok out) :
    ∃ choices, transfer t op y z contracts = .silent choices ∧ Arrives env t y z out choices := by
  obtain ⟨_,_,step,arr⟩ := primitive_step h shape raw (y := y) (z := z) (track := contracts.trackNames)
  unfold transfer
  split
  · rename_i eq
    split at eq <;> try contradiction
    exact ⟨_,rfl,batch_step h eq raw⟩
  · exact ⟨_,step,_,arr⟩

end Vive.Core.Effects.Control
