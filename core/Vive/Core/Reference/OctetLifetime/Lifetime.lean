-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.OctetLifetime.Running
import Vive.Core.Reference.OctetLifetime.Views

namespace Vive.Core.Reference.OctetLifetime
open Counts Interleaving
variable {m n original : Memory} {s : Slots} {live : List Nat} {v : ByteView} {i : Nat}

private theorem noStock (h : ∀ width, stock m i width = 0) : (store m).read i = none := by
  cases read : (store m).read i
  · rfl
  · rename_i bytes
    have empty := h bytes.size
    simp [stock,Store.extent,read] at empty

/-- A lease accounts for the only live claim on its physical region,
    across all extents. This includes a zero-length materialization. -/
theorem Inventory.sole (h : Inventory base m (add (ticket i len) rest)) (width : Nat) :
    base i width = 0 ∧ rest i width = 0 := by
  have seen : (store m).extent i = some len := h.claim (by simp [add,ticket]; omega)
  have accounts := congrFun (congrFun h.accounts i) width
  simp only [stock,seen,add,ticket,true_and,Option.some.injEq] at accounts
  split at accounts <;> omega

theorem Inventory.present (h : Inventory (stock m) n rest) (found : (store m).extent i = some len) :
    (store n).extent i = some len := by
  have exact_ := congrFun (congrFun h.accounts i) len
  simp only [stock,add,found,if_true] at exact_
  split at exact_ <;> first | assumption | omega

theorem Inventory.backed (h : Inventory (stock m) n rest) (before : valid m v) : valid n v := by
  obtain ⟨_,read,range⟩ := valid_extent.mp before
  exact valid_extent.mpr ⟨_,h.present read,range⟩

theorem Session.temporary (h : Session p post (add (stock original) outer) f ks m)
    (member : i ∈ active f.proc f.pc) (loan : f.slots[i]! = some (.byteView v)) :
    Backed m (physical f.proc i v) ∧ (store original).read v.region = none := by
  obtain ⟨_,state,inv⟩ := h
  obtain ⟨_,_,_,held⟩ := state.1.bindings i member
  cases Option.some.inj (held.descriptor.symm.trans loan)
  obtain ⟨_,level⟩ := state.local inv
  refine ⟨held.backed level (active_nodup ..) member,noStock ?_⟩
  unfold resident at level
  rw [apart (active_nodup ..) member,loan] at level
  intro width
  have eq := (level.sole width).1
  unfold add at eq
  omega

/-- A descriptor captured from an outstanding loan at any worker
    cannot designate live storage after an ordinary root exit. -/
theorem Running.noEscape (h : Running p post (stock original) task m) (found : Hosted.focus path task = some a)
    (member : i ∈ active a.frame.proc a.frame.pc) (loan : a.frame.slots[i]! = some (.byteView v))
    (exit : Restored original n) : Backed m (physical a.frame.proc i v) ∧ (store n).read v.region = none := by
  obtain ⟨_,_,state⟩ := h.focus found
  obtain ⟨current,old⟩ := state.temporary member loan
  have end_ := congrFun exit.extent v.region
  unfold Store.extent at end_
  rw [old] at end_
  exact ⟨current,by simpa using end_⟩

theorem Running.preserves (h : Running p post (stock m) task n) (before : valid m view) : valid n view := by
  obtain ⟨_,_,inv⟩ := h
  exact inv.backed before

end Vive.Core.Reference.OctetLifetime
