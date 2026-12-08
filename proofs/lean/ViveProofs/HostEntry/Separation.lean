-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.HostEntry.Arguments
import Vive.Core.Reference.Interleaving.Separation

/-! Top-level byte descriptors are issued in argument order. The
    positions need not be consecutive because intervening host records
    and slices can introduce their own regions. -/
namespace ViveProofs.HostEntry
open Vive.Core Reference

private theorem Binding.region {v : ByteView} (b : Binding rs ty x start value added) (h : value = .byteView v) :
    v.region = .stored start ∧ added.size = 1 := by
  cases b <;> try (cases h <;> exact ⟨rfl,rfl⟩)
  case integer => unfold integerValue at h; split at h <;> contradiction

private def At (slots : List (Option Value)) (i : Nat) (v : ByteView) := slots[i]? = some (some (.byteView v))

private theorem Arguments.lower (bound : Arguments rs d xs start slots adds) (h : At slots i v) :
    ∃ k, v.region = .stored k ∧ start ≤ k := by
  induction bound generalizing i with
  | nil => cases i <;> contradiction
  | vacant _ _ ih => cases i with | zero => cases h | succ k => exact ih (i := k) h
  | live _ head _ ih =>
    cases i with
    | zero =>
      obtain ⟨reg,_⟩ := head.region (Option.some.inj (Option.some.inj h))
      exact ⟨_,reg,Nat.le_refl _⟩
    | succ _ =>
      obtain ⟨k,reg,lower⟩ := ih h
      exact ⟨k,reg,Nat.le_trans (Nat.le_add_right _ _) lower⟩

def Ordered (u v : ByteView) := ∃ i j, u.region = .stored i ∧ v.region = .stored j ∧ i < j

private theorem Arguments.increasing (bound : Arguments rs d xs start slots adds)
    (left : At slots i u) (right : At slots j v) (before : i < j) : Ordered u v := by
  induction bound generalizing i j with
  | nil => cases i <;> contradiction
  | vacant _ _ ih =>
    cases i with
    | zero => cases left
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact ih (i := i) (j := j) left right (by omega)
  | live _ head more ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        obtain ⟨pos,len⟩ := head.region (Option.some.inj (Option.some.inj left))
        obtain ⟨k,reg,lower⟩ := more.lower (i := j) right
        exact ⟨_,k,pos,reg,by omega⟩
      | succ i => exact ih left right (by omega)

private theorem place {args : Slots} (view : args[i]! = some (.byteView v)) : At args.toList i v := by
  rw [CallInventory.value_eq_join] at view
  unfold At
  rw [Array.getElem?_toList]
  cases h : args[i]? <;> simp [h] at view
  simp [view]

theorem Initial.ordered {i j : Nat} {u v : ByteView} (bound : Initial graph d inputs args m)
    (left : args[i]! = some (.byteView u)) (right : args[j]! = some (.byteView v)) (before : i < j) :
    Ordered u v := by
  obtain ⟨_,args,_⟩ := bound
  exact args.increasing (place left) (place right) before

theorem Initial.exclusive {q : CheckedProc} (bound : Initial graph q.decl inputs args m) :
    Interleaving.Hosted.ExclusiveArgs graph.records q args := by
  intro i j ne _ u v left right reg idx a b
  have same : u.region = v.region := a.1.trans b.1.symm
  have apart {x y : ByteView} (ord : Ordered x y) : x.region ≠ y.region := by
    obtain ⟨_,_,l,r,lt⟩ := ord
    rw [l,r]
    exact fun eq => (Nat.ne_of_lt lt) (ByteRegion.stored.inj eq)
  rcases ne with impossible | ne
  · contradiction
  · rcases Nat.lt_or_gt_of_ne ne with before | after
    · exact apart (bound.ordered left right before) same
    · exact apart (bound.ordered right left after) same.symm

end ViveProofs.HostEntry
