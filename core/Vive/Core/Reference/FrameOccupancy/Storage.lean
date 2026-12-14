-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Transition.Storage
import Vive.Core.Reference.FrameOccupancy.Products
import Vive.Core.Reference.FrameOccupancy.Allocation

namespace Vive.Core.Reference.FrameOccupancy.Composition
open Ownership

variable {resources : Resources}

theorem Matches.value (seen : Matches rs args a s) (h : a[i]!.fits shape)
    (read : liveAt s i = .ok v) : Shaped rs shape v := by
  obtain ⟨x,same,typed⟩ := Fact.shaped (seen.slot i) h
  rw [source_slot read] at same
  cases same
  exact typed

theorem Matches.update (seen : Matches rs args a s) (place : a[i]! = .data shape)
    (typed : Shaped rs shape v) : Matches rs args a (s.set! i (some v)) := by
  have extended := seen.put i (f := a[i]!) (v := some v) (by rw [place]; exact ⟨v,rfl,typed⟩)
  have unchanged : a.set! i a[i]! = a := by
    by_cases h : i < a.size
    · rw [getElem!_pos a i h]
      simp [Array.set!_eq_setIfInBounds,Array.setIfInBounds,h]
    · simp [Array.set!_eq_setIfInBounds,Array.setIfInBounds,h]
  simpa only [unchanged] using extended

theorem cells {f : Value → Prop} {xs : Array (Option Value)}
    (h : ∀ v, some v ∈ xs → f v) (fresh : ∀ v, x = some v → f v) :
    ∀ v, some v ∈ xs.set! i x → f v := by
  intro v hv
  obtain ⟨j,hit⟩ := Array.mem_iff_getElem?.mp hv
  simp only [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds] at hit
  split at hit
  · split at hit
    · exact fresh v (Option.some.inj hit)
    · contradiction
  · exact h v (Array.mem_of_getElem? hit)

theorem Matches.table (seen : Matches rs args a s) (src : a[i]! = .data (.indexed t))
    (read : readIndexed s i = .ok (n,xs)) :
    (∀ v, some v ∈ xs → Shaped rs (layout rs t) v) ∧ occupiedCells xs = n ∧ s[i]! = some (.indexed n xs) := by
  obtain ⟨v,hv,more⟩ := Result.bind_ok read
  have holds := seen.value (shape := .indexed t) (.inr (by rw [src]; rfl)) hv
  cases holds
  cases more
  exact ⟨by assumption,by assumption,source_slot hv⟩

private theorem empty_table (a : Asset) (n : Nat) :
    a.frame (Array.replicate n (none : Option Value)) = 0 := by apply weight.zero; simp

theorem Matches.bufferItems (seen : Matches rs args row s) (direct : row[i]! = .data (.buffer t))
    (read : readBuffer s i = .ok (cap,xs)) :
    (∀ v ∈ xs, Shaped rs (layout rs t) v) ∧ s[i]! = some (.buffer cap xs) := by
  obtain ⟨_,held,data⟩ := Result.bind_ok read
  cases seen.value (.inr (show row[i]!.kind = some (.buffer t) by rw [direct]; rfl)) held
  cases data
  exact ⟨by assumption,source_slot held⟩

theorem Matches.declined (seen : Matches rs args row s) :
    (Edges.mk next (some row)).observed rs args ⟨false,s,m⟩ ∧ (safeOp rs row op → Step s m ⟨false,s,m⟩) :=
  ⟨⟨_,rfl,seen⟩,fun _ => unchanged _ _⟩

/-- Shape follows the checked transfer. Conservation also requires the
    guard on the destinations that the operation replaces. -/
theorem storage_sound (seen : Matches rs args row s)
    (raw : runOp policy s m op = .ok out) (known : storage rs row typed op = some edges) :
    edges.observed rs args out ∧ (safeOp rs row op → Step s m out) := by
  cases op <;> try contradiction
  case init dst cap | sinit dst cap =>
    simp only [storage] at known
    split at known <;> cases known
    obtain ⟨n,_,done⟩ := Result.bind_ok raw
    cases allowed : Reference.request policy m n.toNat with
    | mk ok mem =>
      cases ok <;> simp only [allowed,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,pure_bind] at done
      · cases done; exact ⟨⟨_,rfl,seen⟩,fun _ => refused allowed⟩
      cases done
      refine ⟨seen.put dst ?_,fun guard => charge seen guard allowed (by simp [empty_table])⟩
      first | exact Fact.stored (.buffer (by simp)) | exact Fact.stored (.indexed (by simp) (occupiedCells.init _))
  case put store cell =>
    simp only [storage] at known
    split at known <;> try contradiction
    rename_i t kind
    split at known <;> cases known
    rename_i fits
    obtain ⟨⟨cap,xs⟩,read,next⟩ := Result.bind_ok raw
    obtain ⟨items,buf⟩ := seen.bufferItems kind read
    dsimp only at next
    split at next
    · cases next; exact seen.declined
    obtain ⟨_,_,more⟩ := Result.bind_ok next
    obtain ⟨v,rv,done⟩ := Result.bind_ok more
    cases done
    constructor
    · apply (seen.put cell (f := .vacant) rfl).put store
      rw [kind]
      exact Fact.stored (.buffer (by
        intro x member
        rcases Array.mem_push.mp member with earlier | rfl
        · exact items _ earlier
        · exact seen.value fits rv))
    intro guard
    have item := source_slot rv
    exact preserved fun a => a.pair (inFrame item) (inFrame buf) (bne_iff_ne.mp guard).symm (by
      simp [buf,item]; omega)
  case take store cell =>
    simp only [storage] at known
    split at known <;> cases known
    rename_i t kind
    obtain ⟨⟨cap,xs⟩,read,next⟩ := Result.bind_ok raw
    obtain ⟨items,buf⟩ := seen.bufferItems kind read
    dsimp only at next
    split at next <;> cases next
    · rename_i v last
      have eq : xs.pop.push v = xs := by
        obtain ⟨nonempty,atEnd⟩ := Array.getElem?_eq_some_iff.mp last
        rw [← atEnd]
        simpa [Array.back!,getElem!_pos xs (xs.size-1) nonempty] using
          (Array.eq_push_pop_back!_of_size_ne_zero (xs := xs) (by omega)).symm
      constructor
      · rw [←eq] at items
        exact (seen.update kind (.buffer (fun x hit => items x (Array.mem_push.mpr (.inl hit))))).put cell
          (Fact.stored (items v (Array.mem_push.mpr (.inr rfl))))
      intro guard
      obtain ⟨ne,spare⟩ := Bool.and_eq_true_iff.mp guard
      exact preserved fun a => a.pair (inFrame buf) (within seen spare) (bne_iff_ne.mp ne) (by
        have size := congrArg (fun ys : Array Value => weight a.value ys.toList) eq
        simp [buf,omitted a (seen.slot cell) spare] at size ⊢; omega)
    · exact seen.declined
  case sput store idx cell =>
    simp only [storage] at known
    split at known <;> try contradiction
    rename_i t kind
    split at known <;> cases known
    rename_i fits
    obtain ⟨⟨n,xs⟩,read,step⟩ := Result.bind_ok raw
    obtain ⟨items,count,table⟩ := seen.table kind read
    obtain ⟨i,_,done⟩ := Result.bind_ok step
    dsimp only at done
    split at done
    · rename_i hole
      obtain ⟨v,rv,done⟩ := Result.bind_ok done
      cases done
      constructor
      · apply (seen.put cell (f := .vacant) rfl).put store
        rw [kind]
        exact Fact.stored (.indexed (cells items (by intro v' eq; cases eq; exact seen.value fits rv))
          (by rw [occupiedCells.vacant hole,count]))
      intro guard
      have item := source_slot rv
      exact preserved fun a => a.pair (inFrame item) (inFrame table) (bne_iff_ne.mp guard).symm (by
        simp only [item,table,Asset.some,Asset.none,Asset.indexed,a.insert hole]
        simp [Array.set!_eq_setIfInBounds]; omega)
    · cases done; exact seen.declined
  case stake store idx cell =>
    simp only [storage] at known
    split at known <;> cases known
    rename_i t kind
    obtain ⟨⟨n,xs⟩,read,step⟩ := Result.bind_ok raw
    obtain ⟨items,count,table⟩ := seen.table kind read
    obtain ⟨i,_,done⟩ := Result.bind_ok step
    dsimp only at done
    split at done <;> cases done
    · rename_i v here
      constructor
      · have value := items v (Array.mem_of_getElem? (occupiedCells.full here))
        exact (seen.update kind (.indexed (cells items (by simp))
          (by have := occupiedCells.removed here; omega))).put cell (Fact.stored value)
      intro guard
      obtain ⟨ne,spare⟩ := Bool.and_eq_true_iff.mp guard
      exact preserved fun a => a.pair (inFrame table) (within seen spare) (bne_iff_ne.mp ne) (by
        have empty := a.remove here
        simp [table,omitted a (seen.slot cell) spare,Array.set!_eq_setIfInBounds] at empty ⊢
        omega)
    · exact seen.declined

end Vive.Core.Reference.FrameOccupancy.Composition
