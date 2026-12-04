-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Steps
import Vive.Core.Reference.FrameOccupancy.Facts
import Vive.Core.ReadWindowBounds

/-!
# Length decrease at a successful buffer take

This law measures the actual initialized cells in the receiver.
It applies to owning and referenced buffers, at any capacity.
Distinct receiver and item positions preserve the shortened
buffer through publication of the item.
-/
namespace ViveProofs.Ownership.Termination
open Vive.Core Reference

def count : Option Value → Nat
  | some (.buffer _ xs) | some (.reference (.buffer _ xs)) => xs.size
  | _ => 0

theorem readCount (read : readBuffer s i = .ok (cap,cells)) : i < s.size ∧ count s[i]! = cells.size := by
  obtain ⟨v,live,got⟩ := Result.bind_ok read
  have value := FrameOccupancy.Composition.source_slot live
  have size : i < s.size := by
    by_cases no : i < s.size
    · exact no
    rw [getElem!_neg s i no] at value
    contradiction
  refine ⟨size,?_⟩
  rw [value]
  split at got <;> cases got <;> rfl

theorem taken (apart : i ≠ j) (ran : runOp policy slots mem (.take i j) = .ok out) (yes : out.ok) :
    count out.slots[i]! + 1 = count slots[i]! := by
  simp only [runOp] at ran
  obtain ⟨⟨cap,cells⟩,live,tail⟩ := Result.bind_ok ran
  obtain ⟨size,old⟩ := readCount live
  cases last : cells.back? with
  | none => simp [last,pure,Except.pure] at tail; cases tail; contradiction
  | some v =>
    simp only [last,pure,Except.pure] at tail
    cases tail
    have nonzero : 0 < cells.size := by
      by_cases nz : 0 < cells.size
      · exact nz
      have empty := Array.eq_empty_of_size_eq_zero (by omega : cells.size = 0)
      simp [empty] at last
    rw [old]
    simp [getElem!_def,Array.set!_eq_setIfInBounds,Ne.symm apart,size,count]
    omega

theorem Turn.raw (step : Turn g q pc s dst t) : ∃ policy, RawStep q policy pc s dst t := by
  cases step with
  | jump site => exact ⟨{},.jump site⟩
  | op site ran => exact ⟨_,.op site ran⟩
  | refused site pre =>
    rename_i name ts args ws y
    cases ws with
    | nil => simp [prepare_empty] at pre
    | cons => exact ⟨{},.windowRefused site⟩
  | reply site _ => exact ⟨{},.call site _ _⟩

theorem Turn.kept {op : Op} (step : Turn g q pc s dst t) (site : q.code[pc]? = some (.step op y n))
    (held : ScalarInputs.untouched i op) : t[i]! = s[i]! := by
  obtain ⟨_,raw⟩ := step.raw
  simp only [getElem!_def,ReadWindows.untouched_step site held raw]

theorem Turn.pop (step : Turn g q pc s dst t) (site : q.code[pc]? = some (.step (.take i j) y n)) (apart : i ≠ j) :
    (dst = y ∧ count t[i]! < count s[i]!) ∨ (dst = n ∧ t = s) := by
  cases step with
  | jump hit | refused hit _ | reply hit _ => rw [site] at hit; cases hit
  | op hit ran =>
    cases Option.some.inj (hit.symm.trans site)
    rename_i out
    cases bit : out.ok with
    | false => exact .inr ⟨by simp [bit],runOp_refused ran bit⟩
    | true =>
      have advance := taken apart ran bit
      exact .inl ⟨by simp [bit],by omega⟩

end ViveProofs.Ownership.Termination
