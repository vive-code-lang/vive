-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.OwnerDefaults.Effects
import Vive.Core.Reference.CallCustody

/-! Patching an owner commutes with transferring its unique argument
    into a helper and restoring a unique formal on either return. -/
namespace Vive.Compiler.Optimization.OwnerDefaults
open Core Reference

namespace Patch
variable {args : List Nat} {i j k x : Nat} {s : Slots}

private theorem route (one : args.count i = 1) (at_ : args[j]? = some i) (h : args[k]? = some x) :
    x = i ↔ k = j := by
  constructor
  · intro e; subst x; exact CallCustody.unique_position one h at_
  · intro e; subst k; exact Option.some.inj (h.symm.trans at_)

theorem moveArgs (d : Patch) (mem : i ∈ args) :
    Reference.moveArgs (d.slots i s) args = Reference.moveArgs s args := by
  induction args generalizing s with
  | nil => contradiction
  | cons k ks ih =>
    change Reference.moveArgs ((d.slots i s).set! k none) ks = Reference.moveArgs (s.set! k none) ks
    rcases List.mem_cons.mp mem with eq|more
    · rw [←eq,d.replace]
    · rw [show (d.slots i s).set! k none = d.slots i (s.set! k none) from Visibility.clear.symm,ih more]

def gather (s : Slots) (args : List Nat) := (args.map (fun i => s[i]!)).toArray

theorem gather_slots (d : Patch) (one : args.count i = 1) (at_ : args[j]? = some i) :
    gather (d.slots i s) args = d.slots j (gather s args) := by
  apply Array.ext_getElem?
  intro k
  change ((args.map (fun a => (d.slots i s)[a]!)).toArray)[k]? = _
  conv => rhs; rw [slots,Visibility.project,Array.getElem?_mapIdx]
  simp only [gather,List.getElem?_toArray,List.getElem?_map]
  cases h : args[k]? with
  | none => rfl
  | some x =>
    simp only [Option.map_some,slot,route one at_ h]
    by_cases same : k = j
    · simp [(route one at_ h).mpr same,same]
    · simp [mt (route one at_ h).mp same,same]

private theorem initial (d : Patch) (i) (s) : initialView (d.slots i s) = initialView s := by
  by_cases same : d.slots i s = s
  · rw [same]
  obtain ⟨o,held⟩ := held same
  funext src
  cases src with
  | literal _ => rfl
  | input k =>
    by_cases same : k = i
    · subst k
      simp [initialView,slots,Visibility.project,held,edit,value]
    · rw [initialView,initialView,show (d.slots i s)[k]? = s[k]? from Visibility.get (by simp [same])]

theorem entered (d : Patch) (inside : j < s.size) :
    entrySlots proc (d.slots j s) = d.slots j (entrySlots proc s) := by
  let locals (xs : Slots) := proc.decl.locals.toArray.map (fun p => (p.byteSource.bind (initialView xs)).map Value.byteView)
  have eq : locals (d.slots j s) = locals s := by simp only [locals,initial]
  change d.slots j s ++ locals (d.slots j s) = d.slots j (s ++ locals s)
  rw [eq]
  apply Array.ext_getElem?
  intro k
  have size : (d.slots j s).size = s.size := Visibility.size
  by_cases left : k < s.size
  · rw [Array.getElem?_append_left (by rw [size]; exact left)]
    simp only [slots,Visibility.project,Array.getElem?_mapIdx,Array.getElem?_append_left left]
  · have right : s.size ≤ k := by omega
    rw [Array.getElem?_append_right (by rw [size]; exact right),size]
    rw [show (d.slots j (s ++ locals s))[k]? = (s ++ locals s)[k]? from Visibility.get (by simp; omega)]
    rw [Array.getElem?_append_right right]

theorem entered_args (d : Patch) (one : args.count i = 1) (at_ : args[j]? = some i) :
    entrySlots proc (gather (d.slots i s) args) = d.slots j (entrySlots proc (gather s args)) := by
  rw [gather_slots d one at_,entered]
  simpa [gather] using (List.getElem?_eq_some_iff.mp at_).1

private abbrev restore (s out : Slots) (xs : List (Nat × Nat)) :=
  xs.foldl (fun (s : Slots) (x,k) => s.set! x out[k]!) s

private theorem overwrite (d : Patch) (out : Slots) (xs : List (Nat × Nat)) (mem : (i,j) ∈ xs) :
    restore (d.slots i s) out xs = restore s out xs := by
  induction xs generalizing s with
  | nil => contradiction
  | cons pair xs ih =>
    rcases pair with ⟨x,k⟩
    change restore ((d.slots i s).set! x out[k]!) out xs = restore (s.set! x out[k]!) out xs
    by_cases e : x = i
    · subst x; rw [d.replace]
    · rw [show (d.slots i s).set! x out[k]! = d.slots i (s.set! x out[k]!) from (Visibility.write (by simp [e])).symm]
      apply ih
      exact (List.mem_cons.mp mem).resolve_left (fun h => e (congrArg Prod.fst h).symm)

private theorem restore_slots (d : Patch) (out : Slots) (xs : List (Nat × Nat))
    (mapping : ∀ p ∈ xs, p.1 = i ↔ p.2 = j) :
    restore (d.slots i s) (d.slots j out) xs = d.slots i (restore s out xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons pair xs ih =>
    rcases pair with ⟨x,k⟩
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp mapping
    have map : x = i ↔ k = j := here
    change restore ((d.slots i s).set! x (d.slots j out)[k]!) _ _ = d.slots i (restore (s.set! x out[k]!) out xs)
    rw [← ih rest,slot]
    by_cases hit : x = i
    · rw [if_pos (map.mp hit)]
      rw [show d.slots i (s.set! x out[k]!) = (d.slots i s).set! x (out[k]!.bind d.edit) from
        Visibility.hidden_write (by simp [hit])]
    · rw [if_neg (mt map.mpr hit)]
      rw [show d.slots i (s.set! x out[k]!) = (d.slots i s).set! x out[k]! from Visibility.write (by simp [hit])]

theorem restoreArgs (d : Patch) (one : args.count i = 1) (at_ : args[j]? = some i) :
    Reference.restoreArgs s args (d.slots j out) = d.slots i (Reference.restoreArgs s args out) := by
  change restore s (d.slots j out) args.zipIdx = d.slots i (restore s out args.zipIdx)
  rw [← restore_slots d out args.zipIdx (i := i) (j := j),overwrite d _ _ (List.mem_zipIdx_iff_getElem?.mpr at_)]
  exact fun ⟨_,_⟩ h => route one at_ (List.mem_zipIdx_iff_getElem?.mp h)

end Patch

end Vive.Compiler.Optimization.OwnerDefaults
