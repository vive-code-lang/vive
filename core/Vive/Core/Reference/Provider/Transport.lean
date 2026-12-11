-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.CallCustody
import Vive.Core.Reference.Provider.Admission
import Vive.Core.Reference.Provider.Frame
import Vive.Core.Reference.Provider.Memory

namespace Vive.Core.Reference.Provider

/-- One complete buffer crosses the provider boundary on success. On
    refusal the original entry value returns unchanged, including vacancy. -/
inductive Exchange (shape : Payload) (element : Ty) : Option Value → Bool → Option Value → Prop where
  | refused : Exchange shape element before false before
  | sent : Exchange shape element (some v) true none
  | received (typed : shape (.buf element) v) : Exchange shape element none true (some v)

theorem Contract.transport {i j : Nat} {f : Machine.Frame} (host : Contract shape d actual m out)
    (check : Foreign.checkShape d records = .ok ()) (formal : d.args[j]? = some slot)
    (ty : slot.ty = .buf elem) (occupancy : actual[j]!.isSome = slot.live)
    (prepared : prepareCall f.slots xs ws = .ok (some (actual,parents)))
    (arg : xs[j]? = some i) (once : xs.count i = 1) (inside : i < f.slots.size)
    (whole : ∀ w ∈ ws, w.position ≠ j) :
    actual[j]! = f.slots[i]! ∧ (moveArgs f.slots xs)[i]! = none ∧
    (∀ k, xs[k]? = some i → k = j) ∧
    Exchange shape elem f.slots[i]! out.ok (resume f xs parents yes no out).slots[i]! := by
  have entry : actual[j]! = f.slots[i]! := by
    rw [CallInventory.value_eq_join,(prepare_plain prepared whole).1]
    simp [List.getElem?_toArray,List.getElem?_map,arg]
  refine ⟨entry,?_,fun _ hit => CallCustody.unique_position once hit arg,?_⟩
  · rw [CallInventory.value_eq_join, CallCustody.saved_slot, if_pos (List.mem_of_getElem? arg)]
  have last : i ∉ xs.drop (j+1) := by
    obtain ⟨bound,hit⟩ := List.getElem?_eq_some_iff.mp arg
    have layout : xs.take j ++ i :: xs.drop (j+1) = xs := by
      rw [← hit,← List.drop_eq_getElem_cons bound,List.take_append_drop]
    rw [← layout,List.count_append,List.count_cons_self] at once
    exact List.count_eq_zero.mp (by omega)
  rw [← entry, CallInventory.value_eq_join (resume ..).slots,resume_whole prepared arg last inside whole]
  change Exchange shape elem actual[j]! out.ok out.slots[j]!
  obtain ⟨staged,written,frame⟩ := host.frame
  have permission := Foreign.transfers check (List.mem_of_getElem? formal)
  obtain ⟨refused,sent⟩ := buffer (staged := staged) formal ty permission occupancy
  rw [frame]
  cases edge : out.ok
  · rw [refused]
    exact .refused
  rw [sent]
  cases input : actual[j]! with
  | some v =>
    have live : slot.live = true := by simpa [input] using occupancy.symm
    simp only [live,if_true]
    exact .sent
  | none =>
    have vacant : slot.live = false := by simpa [input] using occupancy.symm
    have pub := (Foreign.descriptor_output_publication formal ty vacant permission out.ok).mpr edge
    obtain ⟨v,hit,typed⟩ := written _ _ pub
    simp only [vacant, Bool.false_eq_true, if_false, hit]
    exact .received (ty ▸ typed)

end Vive.Core.Reference.Provider
