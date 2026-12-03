-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Storage
import Vive.Core.IndexedBuffer

namespace Vive.Core.Reference.FrameOccupancy.Composition

variable {resources : Resources}

private theorem resident_mem {xs : Array (Option Value)} {i : Nat} (atI : xs[i]?.join = some v) :
    some v ∈ xs := by
  cases get : xs[i]? <;> simp [get] at atI
  exact atI ▸ Array.mem_of_getElem? get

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

def sparse (rs : List Record) (a : Facts) : Op → Option Edges
  | .smove src _ dst _ => do
    let .data (.indexed _) := a[src]! | none
    if a[src]! = a[dst]! then return ⟨a,some a⟩
    none
  | .exchangeField table _ field item => do
    let .data (.indexed t) := a[table]! | none
    let .product members := layout rs t | none
    let ty ← members[field]?
    if a[item]!.fits (layout rs ty) then
      return ⟨a.set! item (Fact.store (layout rs ty)),some a⟩
    none
  | .smoveWithin table .. | .srotate table .. => do
    let .data (.indexed _) := a[table]! | none
    return ⟨a,some a⟩
  | _ => none

theorem sparse_sound (seen : Matches rs args a s)
    (ran : runOp policy s mem op = .ok out) (known : sparse rs a op = some edges) :
    edges.observed rs args out := by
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
      obtain ⟨source,lc,_⟩ := seen.table left xr
      obtain ⟨target,rc,_⟩ := seen.table right yr
      have value := source v (resident_mem atI)
      have rest := cells (i := i.toNat) (x := none) source (by simp)
      have fewer := occupiedCells.removed atI
      split at done
      · rename_i free
        split at done <;> cases done
        · have same : src = dst := beq_iff_eq.mp ‹(src == dst) = true›
          rw [same,yr] at xr
          cases xr
          exact seen.update left (.indexed (cells rest (by simpa using value))
            ((occupiedCells.vacant (occupiedCells.leaving atI free) v).trans (fewer.trans lc)))
        · exact (seen.update left (.indexed rest (by omega))).update right
            (.indexed (cells target (by simpa using value)) (by rw [occupiedCells.vacant free,rc]))
      · cases done; exact ⟨_,rfl,seen⟩
    · cases done; exact ⟨_,rfl,seen⟩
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
      obtain ⟨types,count,_⟩ := seen.table shape read
      obtain ⟨old,updated⟩ := replaceField (fields ▸ types _ (resident_mem atI)) member (seen.value fits hv)
      exact (seen.update shape (.indexed (cells types (by simp [fields,updated]))
        ((occupiedCells.changed atI _).trans count))).put item (Fact.stored old)
    · cases done; exact ⟨_,rfl,seen⟩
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
      apply seen.update shape
      obtain ⟨items,count,_⟩ := seen.table shape read
      exact .indexed (fun v has => items v (by simpa using perm.mem_iff.mp (by simpa using has)))
        ((weight.perm _ perm).trans count)
    · cases done; exact ⟨_,rfl,seen⟩

end Vive.Core.Reference.FrameOccupancy.Composition
