-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Allocation
import Vive.Core.Reference.FrameOccupancy.Guard
import Vive.Core.Reference.FrameOccupancy.Operations

namespace Vive.Core.Reference.Ownership
open FrameOccupancy.Composition

theorem owner_buffer {i : Nat} (seen : Matches rs args row s) (direct : row[i]! = .data (.buffer t))
    (read : readBuffer s i = .ok (cap,xs)) : s[i]! = some (.buffer cap xs) := by
  obtain ⟨_,held,data⟩ := Result.bind_ok read
  cases seen.value (.inr (show row[i]!.kind = some (.buffer t) by rw [direct]; rfl)) held
  cases data
  exact source_slot held

private theorem empty_table (a : Asset) (n : Nat) :
    a.frame (Array.replicate n (none : Option Value)) = 0 := by apply weight.zero; simp

private theorem insert (a : Asset) {s : Slots} (vacant : s[i]? = some none) (v : Value) :
    a.frame (s.set! i (some v)) = a.frame s + a.value v := by
  simpa [Asset.frame] using weight.set a.slot vacant (some v)

private theorem remove (a : Asset) {s : Slots} (held : s[i]?.join = some v) :
    a.frame (s.set! i none) + a.value v = a.frame s := by
  simpa [Asset.frame] using weight.set a.slot (occupiedCells.full held) none

theorem storage_balance (seen : Matches rs args row s) (guard : safeOp rs row op)
    (raw : runOp policy s m op = .ok out) (known : storage rs row typed op = some edges) :
    Step s m out := by
  cases op <;> try contradiction
  case init dst cap | sinit dst cap =>
    obtain ⟨n,_,done⟩ := Result.bind_ok raw
    cases allowed : Reference.request policy m n.toNat with
    | mk ok mem =>
      cases ok <;> simp only [allowed,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,pure_bind] at done
      · cases done; exact refused allowed
      cases done
      exact charge seen guard allowed (by simp [empty_table])
  case put src dst =>
    simp only [storage] at known
    split at known <;> try contradiction
    rename_i t kind
    obtain ⟨⟨cap,xs⟩,read,next⟩ := Result.bind_ok raw
    have buf := owner_buffer seen kind read
    dsimp only at next
    split at next
    · cases next; exact unchanged _ _
    obtain ⟨_,_,more⟩ := Result.bind_ok next
    obtain ⟨v,rv,done⟩ := Result.bind_ok more
    cases done
    have item := source_slot rv
    exact preserved fun a => a.pair (inFrame item) (inFrame buf) (bne_iff_ne.mp guard).symm (by
      simp [buf,item]; omega)
  case take src dst =>
    simp only [storage] at known
    split at known <;> try contradiction
    rename_i t kind
    obtain ⟨⟨cap,xs⟩,read,next⟩ := Result.bind_ok raw
    have buf := owner_buffer seen kind read
    dsimp only at next
    split at next <;> cases next
    · rename_i v last
      obtain ⟨ne,spare⟩ := Bool.and_eq_true_iff.mp guard
      have eq : xs.pop.push v = xs := by
        have nonempty := (Array.getElem?_eq_some_iff.mp last).1
        have atEnd := (Array.getElem?_eq_some_iff.mp last).2
        rw [← atEnd]
        simpa [Array.back!,getElem!_pos xs (xs.size-1) nonempty] using (Array.eq_push_pop_back!_of_size_ne_zero (xs := xs) (by omega)).symm
      exact preserved fun a => a.pair (inFrame buf) (within seen spare) (bne_iff_ne.mp ne) (by
        have size := congrArg (fun ys : Array Value => weight a.value ys.toList) eq
        simp [buf,omitted a (seen.slot dst) spare] at size ⊢; omega)
    · exact unchanged _ _
  case sput src idx dst =>
    simp only [storage] at known
    split at known <;> try contradiction
    rename_i t kind
    obtain ⟨⟨n,xs⟩,read,step⟩ := Result.bind_ok raw
    have table := (seen.table kind read).2.2
    obtain ⟨i,_,done⟩ := Result.bind_ok step
    dsimp only at done
    split at done
    · rename_i hole
      obtain ⟨v,rv,done⟩ := Result.bind_ok done
      cases done
      have item := source_slot rv
      exact preserved fun a => a.pair (inFrame item) (inFrame table) (bne_iff_ne.mp guard).symm (by
        simp only [item,table,Asset.some,Asset.none,Asset.indexed,insert a hole]
        simp [Array.set!_eq_setIfInBounds]; omega)
    · cases done; exact unchanged _ _
  case stake src idx dst =>
    simp only [storage] at known
    split at known <;> try contradiction
    rename_i t kind
    obtain ⟨⟨n,xs⟩,read,step⟩ := Result.bind_ok raw
    have table := (seen.table kind read).2.2
    obtain ⟨i,_,done⟩ := Result.bind_ok step
    dsimp only at done
    split at done <;> cases done
    · rename_i v here
      obtain ⟨ne,spare⟩ := Bool.and_eq_true_iff.mp guard
      exact preserved fun a => a.pair (inFrame table) (within seen spare) (bne_iff_ne.mp ne) (by
        have empty := remove a here
        simp [table,omitted a (seen.slot dst) spare,Array.set!_eq_setIfInBounds] at empty ⊢
        omega)
    · exact unchanged _ _

theorem sparse_balance (seen : Matches rs args row s) (guard : safeOp rs row op)
    (raw : runOp policy s m op = .ok out) (known : sparse rs row op = some edges) :
    Step s m out := by
  cases op <;> try contradiction
  case smove src first dst last =>
    simp only [sparse] at known
    split at known <;> try contradiction
    rename_i t left
    split at known <;> cases known
    rename_i both
    have right := both.symm.trans left
    obtain ⟨⟨l,xs⟩,xr,next⟩ := Result.bind_ok raw
    obtain ⟨⟨r,ys⟩,yr,next⟩ := Result.bind_ok next
    obtain ⟨i,_,next⟩ := Result.bind_ok next
    obtain ⟨j,_,done⟩ := Result.bind_ok next
    have fromSlot := (seen.table left xr).2.2
    have toSlot := (seen.table right yr).2.2
    dsimp only at done
    split at done
    · rename_i v atI
      split at done
      · rename_i free
        split at done <;> cases done
        · have same : src = dst := beq_iff_eq.mp ‹(src == dst) = true›
          rw [same,yr] at xr
          cases xr
          exact preserved fun a => a.replace (by
            simp only [fromSlot,Asset.some,Asset.indexed,insert a (occupiedCells.leaving atI free) v,remove a atI]
            simp [Array.set!_eq_setIfInBounds])
        · have diff : src ≠ dst := by simpa using ‹¬ (src == dst) = true›
          exact preserved fun a => a.pair (inFrame fromSlot) (inFrame toSlot) diff (by
            have old := remove a atI
            simp only [fromSlot,toSlot,Asset.some,Asset.indexed,insert a free]
            simp [Array.set!_eq_setIfInBounds] at old ⊢
            omega)
      · cases done; exact unchanged _ _
    · cases done; exact unchanged _ _
  case exchangeField table idx field item =>
    simp only [sparse] at known
    split at known <;> try contradiction
    rename_i t shape
    split at known <;> try contradiction
    rename_i ts fields
    cases member : ts[field]? <;> simp only [member,bind,Option.bind] at known
    · contradiction
    obtain ⟨⟨n,xs⟩,read,next⟩ := Result.bind_ok raw
    obtain ⟨i,_,done⟩ := Result.bind_ok next
    dsimp only at done
    split at done
    · rename_i vs atI
      obtain ⟨v,hv,done⟩ := Result.bind_ok done
      cases done
      obtain ⟨types,_,held⟩ := seen.table shape read
      have occupant := occupiedCells.full atI
      have product := fields ▸ types _ (Array.mem_of_getElem? occupant)
      cases product
      have within := (List.getElem?_eq_some_iff.mp member).1
      have bound : field < vs.length := by omega
      have elem := source_slot hv
      exact preserved fun a => a.pair (inFrame held) (inFrame elem) (bne_iff_ne.mp guard) (by
        have swap := weight.replace a.value (getElem?_pos vs field bound) v
        have store := weight.set a.slot occupant (some (.record (vs.set field v)))
        simp only [held,elem,Asset.some,Asset.indexed,Asset.record,getElem!_pos vs field bound,
          Asset.frame,Array.set!_eq_setIfInBounds,Array.size_setIfInBounds] at store ⊢
        omega)
    · cases done; exact unchanged _ _
  case smoveWithin | srotate =>
    simp only [sparse] at known
    split at known <;> cases known
    rename_i t shape
    obtain ⟨⟨_,xs⟩,read,next⟩ := Result.bind_ok raw
    obtain ⟨_,_,next⟩ := Result.bind_ok next
    obtain ⟨_,_,next⟩ := Result.bind_ok next
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    split at done
    · rename_i moved transition
      cases done
      have perm : moved.toList.Perm xs.toList := by
        first | exact IndexedBuffer.moveWithin_perm transition | exact IndexedBuffer.rotateOccupied_perm transition
      have size : moved.size = xs.size := perm.length_eq
      exact preserved fun a => a.replace (by simp [(seen.table shape read).2.2,Asset.frame,weight.perm _ perm,size])
    · cases done; exact unchanged _ _

private theorem growth_units (a : Asset) (growth : v.growth = some (old,g)) (more : old < n) :
    a.value (g n) = a.value v + a.quota (n-old) := by
  cases v <;> cases growth
  case indexed =>
    have extra (k : Nat) : weight a.slot (List.replicate k none) = 0 := by apply weight.zero; simp
    simp [Asset.indexed,IndexedBuffer.extend,Asset.frame,extra,Asset.quota]
    split <;> omega
  all_goals simp [IndexedBuffer.extend,Asset.quota]; (repeat' split) <;> omega

theorem reserve_balance (raw : runOp policy s m (.reserve i cap) = .ok out) : Step s m out := by
  cases reserve_step raw with
  | unchanged => exact unchanged _ _
  | refused eq => exact refused eq
  | @grown v _ g n _ held grow larger issued =>
    apply funded issued
    intro a
    have old := source_slot held
    have larger := growth_units a grow larger
    have here := a.set s (inFrame old) (some (g n))
    simp only [old,Asset.some,larger] at here
    omega

end Vive.Core.Reference.Ownership
