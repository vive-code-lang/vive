-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive
import Vive.Compiler.Correspondence.Marked.History

/-! An observed word-buffer exchange implements the indexed operation
on its actual arguments. Refusal preserves both original values. -/
namespace Vive.Compiler.Correspondence.Marked
open Core Reference

def Exchange.indexed (r : Exchange) :=
  ∀ i cap cells v, r.name = .item i →
    r.args[0]! = some (.buffer cap cells) → r.args[1]! = some (.word v) →
    match IndexedBuffer.exchange cells i.toNat (.word v) with
    | none => r.ok = false ∧ r.returned[0]! = some (.buffer cap cells) ∧ r.returned[1]! = some (.word v)
    | some (changed,prior) => r.ok = true ∧ r.returned[0]! = some (.buffer cap changed) ∧ r.returned[1]! = some prior

private theorem held {slots : Slots} {i : Nat} {v : Value} (found : slots[i]! = some v) : i < slots.size ∧ liveAt slots i = .ok v := by
  by_cases hit : i < slots.size
  · rw [getElem!_pos slots i hit] at found
    exact ⟨hit,by simp [liveAt,hit,found]⟩
  · rw [getElem!_neg slots i hit] at found
    contradiction

private theorem valid (ran : runOp policy slots mem (.exchange buf (.lit i) elem) = .ok out) :
    (Exchange.item i buf elem slots out).indexed := by
  intro j cap cells item at_ source target
  cases Target.item.inj at_
  simp [Exchange.item] at source target
  have different : buf ≠ elem := by
    intro same
    rw [same,target] at source
    cases source
  obtain ⟨first,a⟩ := held source
  obtain ⟨second,b⟩ := held target
  rw [exchange_buffer_at a (index := .lit i) (i := i) rfl b] at ran
  split at ran
  · rename_i no
    cases ran
    simp [Exchange.item,no,source,target]
  · rename_i changed old yes
    cases ran
    simp [Exchange.item,yes,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.set!_eq_setIfInBounds,
      first,second,different,Ne.symm different]

private theorem localOp (ran : runOp policy slots mem op = .ok out) (member : r ∈ effects q op slots out) :
    r.indexed := by
  rcases List.mem_append.mp member with release | item
  · unfold releases at release
    cases chosen : releaseAt q op <;> simp [chosen] at release
    subst r
    intro i cap cells v impossible
    cases impossible
  · rcases interaction_kind item with text | item
    · intro i cap cells v impossible
      rw [text] at impossible
      cases impossible
    unfold items at item
    split at item
    · simp only [List.mem_singleton] at item
      subst r
      exact valid ran
    · contradiction

theorem Observes.exchanges (seen : Observes p policy oracle q pc slots m h calls point n k) :
    ∀ x ∈ calls, x.indexed := by
  induction seen with
  | ret | release | request | text | item => simp
  | jump _ _ ih | denied _ _ _ ih => exact ih
  | op _ run _ ih =>
    intro x member
    exact (List.mem_append.mp member).elim (localOp run) (ih x)
  | call _ _ _ _ _ _ _ ih | native _ _ _ _ _ _ ih =>
    intro x member
    rcases List.mem_cons.mp member with rfl | later
    · intro i cap data v impossible
      cases impossible
    · exact ih x later

end Vive.Compiler.Correspondence.Marked
