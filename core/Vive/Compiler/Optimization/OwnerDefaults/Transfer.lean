-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.OwnerDefaults.Effects
import Vive.Core.Reference.CallCustody

/-! Patching an owner commutes with transferring its unique argument
    into a helper and restoring a returned formal on either return. -/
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

private theorem byteView (d : Patch) (s : Slots) (i k : Nat) :
    readByteView (d.slots i s) k = readByteView s k := by
  by_cases hit : k = i
  · subst k
    by_cases eq : d.slots i s = s
    · rw [eq]
    obtain ⟨_,held⟩ := held eq
    obtain ⟨a,b⟩ := live held
    simp only [readByteView,a,b]
    rfl
  · rw [readByteView,readByteView,show liveAt (d.slots i s) k = liveAt s k from Visibility.live (by simp [hit])]

private theorem narrow (d : Patch) (i : Nat) (s : Slots) (k : Nat) (v : ByteView) :
    (d.slots i s).set! k (some (.byteView v)) = d.slots i (s.set! k (some (.byteView v))) := by
  symm
  by_cases h : k = i
  · exact Visibility.hidden_write (by simp [h])
  · exact Visibility.write (by simp [h])

theorem prepare (d : Patch) (one : args.count i = 1) (at_ : args[j]? = some i) :
    prepareCall (d.slots i s) args ws =
      (prepareCall s args ws).map (Option.map (fun (vs,parents) => (d.slots j vs,parents))) := by
  apply prepare_map _ (d.gather_slots one at_) (narrow d j) (fun _ _ => (byteView d s i _).symm)
  apply List.map_congr_left
  intro w _
  simp only [windowRead,Patch.readArg]

theorem parents (d : Patch) (ps : List (Nat × ByteView)) :
    restoreParents ps (d.slots i s) = d.slots i (restoreParents ps s) := by
  induction ps generalizing s with
  | nil => rfl
  | cons x xs ih =>
    change restoreParents xs ((d.slots i s).set! x.1 (some (.byteView x.2))) =
      d.slots i (restoreParents xs (s.set! x.1 (some (.byteView x.2))))
    rw [narrow,ih]

private abbrev restore (s out : Slots) (xs : List (Nat × Nat)) :=
  xs.foldl (fun (s : Slots) (x,k) => s.set! x out[k]!) s

variable {d : Patch}

private def Related (d : Patch) (i : Nat) (s t : Slots) := t = s ∨ t = d.slots i s

private theorem install_slot (h : Related d i s t) (mapping : k = j → x = i) (out : Slots) :
    Related d i (s.set! x out[k]!) (t.set! x (d.slots j out)[k]!) := by
  rw [slot]
  by_cases target : x = i
  · subst x
    have same (v) : t.set! i v = s.set! i v := by
      rcases h with rfl|rfl <;> first | rfl | exact d.replace _ _ _
    rw [same]
    split
    · right
      rw [slots,Visibility.hidden_write (m := (· != i)) (i := i) (by simp)]
      exact (d.replace _ _ _).symm
    · exact .inl rfl
  · rw [if_neg (mt mapping target)]
    rcases h with rfl|rfl
    · exact .inl rfl
    · right; symm; exact Visibility.write (by simp [target])

private theorem restore_slots (h : Related d i s t) (out : Slots) (xs : List (Nat × Nat))
    (mapping : ∀ p ∈ xs, p.2 = j → p.1 = i) :
    Related d i (restore s out xs) (restore t (d.slots j out) xs) := by
  induction xs generalizing s t with
  | nil => exact h
  | cons pair xs ih =>
    rcases pair with ⟨x,k⟩
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp mapping
    exact ih (install_slot h here out) rest

/-- A later write to the same actual may replace the patch entirely. -/
theorem restoreArgs (d : Patch) (at_ : args[j]? = some i) (ok : d.SafeAt g ⟨name,pc,i,cs⟩) :
    Changes g name pc cs (Reference.restoreArgs s args out) (Reference.restoreArgs s args (d.slots j out)) := by
  have mapping (pair : Nat × Nat) (h : pair ∈ args.zipIdx) (formal : pair.2 = j) : pair.1 = i := by
    obtain ⟨x,k⟩ := pair
    change k = j at formal
    subst k
    exact Option.some.inj ((List.mem_zipIdx_iff_getElem?.mp h).symm.trans at_)
  have rel := restore_slots (d := d) (s := s) (.inl rfl) out args.zipIdx mapping
  rcases rel with same|changed
  · change Reference.restoreArgs s args (d.slots j out) = Reference.restoreArgs s args out at same
    rw [same]; exact .same
  · change Reference.restoreArgs s args (d.slots j out) = d.slots i (Reference.restoreArgs s args out) at changed
    rw [changed]; exact .patch ok

end Patch

end Vive.Compiler.Optimization.OwnerDefaults
