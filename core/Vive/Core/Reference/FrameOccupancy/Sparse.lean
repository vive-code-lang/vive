-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Transition.Storage
import Vive.Core.Reference.FrameOccupancy.Storage
import Vive.Core.IndexedBuffer

namespace Vive.Core.Reference.FrameOccupancy.Composition
open Ownership

variable {resources : Resources}

theorem replaceField {i : Nat} (fields : Shaped rs (.product ts) (.record vs))
    (member : ts[i]? = some ty) (item : Shaped rs (layout rs ty) v) :
    Shaped rs (layout rs ty) vs[i]! ∧ Shaped rs (.product ts) (.record (vs.set i v)) := by
  cases fields with
  | product width each =>
    obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp member
    have old (j : Nat) (inside : j < ts.length) : Shaped rs (layout rs ts[j]) vs[j] := by
      have member := List.getElem_mem (l := ts.zip vs) (show j < (ts.zip vs).length by simp [← width,inside])
      rw [List.getElem_zip] at member
      exact each _ _ member
    refine ⟨?_,.product (by simp [width]) ?_⟩
    · simpa only [getElem!_pos vs i (by omega),eq] using old i bound
    intro t x member
    obtain ⟨j,within,here⟩ := List.mem_iff_getElem.mp member
    rw [List.getElem_zip] at here
    cases here
    by_cases same : i = j
    · subst j; simpa [eq] using item
    · simpa [same] using old j (by simpa [← width] using within)

theorem sparse_sound (seen : Matches rs args a s)
    (ran : runOp policy s mem op = .ok out) (known : sparse rs a op = some edges) :
    edges.observed rs args out ∧ (safeOp rs a op → Step s mem out) := by
  cases op <;> try contradiction
  case smove src first dst last =>
    simp only [sparse] at known
    split at known <;> try contradiction
    rename_i t left
    split at known <;> cases known
    rename_i both
    have right : a[dst]! = .data (.indexed t) := both.symm.trans left
    obtain ⟨⟨l,xs⟩,xr,next⟩ := Result.bind_ok ran
    obtain ⟨⟨r,ys⟩,yr,next⟩ := Result.bind_ok next
    obtain ⟨i,_,next⟩ := Result.bind_ok next
    obtain ⟨j,_,done⟩ := Result.bind_ok next
    dsimp only at done
    split at done
    · rename_i v atI
      obtain ⟨source,lc,fromSlot⟩ := seen.table left xr
      obtain ⟨target,rc,toSlot⟩ := seen.table right yr
      have value := source v (Array.mem_of_getElem? (occupiedCells.full atI))
      have rest := cells (i := i.toNat) (x := none) source (by simp)
      have fewer := occupiedCells.removed atI
      split at done
      · rename_i free
        split at done <;> cases done
        · have same : src = dst := beq_iff_eq.mp ‹(src == dst) = true›
          rw [same,yr] at xr
          cases xr
          have empty := occupiedCells.leaving atI free
          refine ⟨seen.update left (.indexed (cells rest (by simpa using value))
            ((occupiedCells.vacant empty v).trans (fewer.trans lc))),?_⟩
          exact fun _ => preserved fun a => a.replace (by
            simp only [fromSlot,Asset.some,Asset.indexed,a.insert empty v,a.remove atI]
            simp [Array.set!_eq_setIfInBounds])
        · have diff : src ≠ dst := by simpa using ‹¬ (src == dst) = true›
          refine ⟨(seen.update left (.indexed rest (by omega))).update right
            (.indexed (cells target (by simpa using value)) (by rw [occupiedCells.vacant free,rc])),?_⟩
          exact fun _ => preserved fun a => a.pair (inFrame fromSlot) (inFrame toSlot) diff (by
            have old := a.remove atI
            simp only [fromSlot,toSlot,Asset.some,Asset.indexed,a.insert free]
            simp [Array.set!_eq_setIfInBounds] at old ⊢
            omega)
      · cases done; exact seen.declined
    · cases done; exact seen.declined
  case exchangeField table idx field item =>
    simp only [sparse] at known
    split at known <;> try contradiction
    rename_i t shape
    split at known <;> try contradiction
    rename_i ts fields
    cases member : ts[field]? <;> simp only [member,bind,Option.bind] at known
    · contradiction
    rename_i ty
    split at known <;> cases known
    rename_i fits
    obtain ⟨⟨n,xs⟩,read,next⟩ := Result.bind_ok ran
    obtain ⟨i,_,done⟩ := Result.bind_ok next
    dsimp only at done
    split at done
    · rename_i vs atI
      obtain ⟨v,hv,done⟩ := Result.bind_ok done
      cases done
      obtain ⟨types,count,held⟩ := seen.table shape read
      have occupant := occupiedCells.full atI
      have product := fields ▸ types _ (Array.mem_of_getElem? occupant)
      obtain ⟨old,updated⟩ := replaceField product member (seen.value fits hv)
      refine ⟨(seen.update shape (.indexed (cells types (by simp [fields,updated]))
        ((occupiedCells.changed atI _).trans count))).put item (Fact.stored old),?_⟩
      intro guard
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
    · cases done; exact seen.declined
  case smoveWithin | srotate =>
    simp only [sparse] at known
    split at known <;> cases known
    rename_i t shape
    obtain ⟨⟨_,xs⟩,read,next⟩ := Result.bind_ok ran
    obtain ⟨_,_,next⟩ := Result.bind_ok next
    obtain ⟨_,_,next⟩ := Result.bind_ok next
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    split at done
    · rename_i moved transition
      cases done
      have perm : moved.toList.Perm xs.toList := by
        first | exact IndexedBuffer.moveWithin_perm transition | exact IndexedBuffer.rotateOccupied_perm transition
      obtain ⟨items,count,held⟩ := seen.table shape read
      constructor
      · apply seen.update shape
        exact .indexed (fun v has => items v (by simpa using perm.mem_iff.mp (by simpa using has)))
          ((weight.perm _ perm).trans count)
      have size : moved.size = xs.size := perm.length_eq
      exact fun _ => preserved fun a => a.replace (by simp [held,Asset.frame,weight.perm _ perm,size])
    · cases done; exact seen.declined

end Vive.Core.Reference.FrameOccupancy.Composition
