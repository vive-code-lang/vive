-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Products

namespace Vive.Core.Reference.FrameOccupancy.Composition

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

def storage (rs : List Record) (a : Facts) (typed : Nat → Layout) : Op → Option Edges
  | .init dst _ => do
    let .buffer t := typed dst | none
    return ⟨a.set! dst (.data (.buffer t)),some a⟩
  | .sinit dst _ => do
    let .indexed t := typed dst | none
    return ⟨a.set! dst (.data (.indexed t)),some a⟩
  | .sput table _ item => do
    let .data (.indexed t) := a[table]! | none
    if a[item]!.fits (layout rs t) then
      return ⟨(a.set! item .vacant).set! table a[table]!,some a⟩
    none
  | .stake table _ item => do
    let .data (.indexed t) := a[table]! | none
    return ⟨a.set! item (Fact.store (layout rs t)),some a⟩
  | .put buf item => do
    let .data (.buffer t) := a[buf]! | none
    if a[item]!.fits (layout rs t) then
      return ⟨(a.set! item .vacant).set! buf a[buf]!,some a⟩
    none
  | .take buf item => do
    let .data (.buffer t) := a[buf]! | none
    return ⟨a.set! item (Fact.store (layout rs t)),some a⟩
  | _ => none

theorem storage_sound (seen : Matches rs args a s)
    (ran : runOp policy s mem op = .ok out) (known : storage rs a typed op = some edges) :
    edges.observed rs args out := by
  cases op <;> try contradiction
  case init dst _ | sinit dst _ =>
    simp only [storage] at known
    split at known <;> cases known
    obtain ⟨_,_,done⟩ := Result.bind_ok ran
    dsimp only at done
    split at done <;> cases done
    · exact ⟨_,rfl,seen⟩
    · apply seen.put dst
      first | exact Fact.stored (.buffer (by simp)) | exact Fact.stored (.indexed (by simp) (occupiedCells.init _))
  case sput table idx item =>
    simp only [storage] at known
    split at known <;> try contradiction
    rename_i t shape
    split at known <;> cases known
    rename_i fits
    obtain ⟨⟨n,xs⟩,read,step⟩ := Result.bind_ok ran
    obtain ⟨i,_,done⟩ := Result.bind_ok step
    dsimp only at done
    split at done
    · rename_i hole
      obtain ⟨v,hv,done⟩ := Result.bind_ok done
      cases done
      apply (seen.put item (f := .vacant) rfl).put table
      rw [shape]
      obtain ⟨items,count,_⟩ := seen.table shape read
      exact Fact.stored (.indexed (cells items (by
        intro v' eq; cases eq; exact seen.value fits hv)) (by rw [occupiedCells.vacant hole,count]))
    · cases done; exact ⟨_,rfl,seen⟩
  case stake table idx dst =>
    simp only [storage] at known
    split at known <;> cases known
    rename_i t shape
    obtain ⟨⟨n,xs⟩,read,step⟩ := Result.bind_ok ran
    obtain ⟨i,_,done⟩ := Result.bind_ok step
    dsimp only at done
    split at done <;> cases done
    · rename_i v atI
      obtain ⟨typed,count,_⟩ := seen.table shape read
      have resident : some v ∈ xs := by
        cases get : xs[i.toNat]? <;> simp [get] at atI
        exact atI ▸ Array.mem_of_getElem? get
      exact (seen.update shape (.indexed (cells typed (by simp)) (by have := occupiedCells.removed atI; omega))).put dst (Fact.stored (typed v resident))
    · exact ⟨_,rfl,seen⟩
  case put buf item =>
    simp only [storage] at known
    split at known <;> try contradiction
    rename_i t shape
    split at known <;> cases known
    rename_i fits
    obtain ⟨⟨cap,xs⟩,read,step⟩ := Result.bind_ok ran
    obtain ⟨_,source,values⟩ := Result.bind_ok read
    cases seen.value (shape := .buffer t) (.inr (by rw [shape]; rfl)) source
    rename_i items
    cases values
    dsimp only at step
    split at step
    · cases step; exact ⟨_,rfl,seen⟩
    · obtain ⟨_,_,next⟩ := Result.bind_ok step
      obtain ⟨v,hv,done⟩ := Result.bind_ok next
      cases done
      apply (seen.put item (f := .vacant) rfl).put buf
      rw [shape]
      exact Fact.stored (.buffer (by
        intro x member
        rcases Array.mem_push.mp member with earlier | rfl
        · exact items _ earlier
        · exact seen.value fits hv))
  case take buf item =>
    simp only [storage] at known
    split at known <;> cases known
    rename_i t shape
    obtain ⟨⟨cap,xs⟩,read,done⟩ := Result.bind_ok ran
    obtain ⟨_,source,values⟩ := Result.bind_ok read
    cases seen.value (shape := .buffer t) (.inr (by rw [shape]; rfl)) source with
    | buffer items =>
      cases values
      dsimp only at done
      split at done <;> cases done
      · rename_i value atEnd
        have member : value ∈ xs := Array.mem_of_getElem? atEnd
        have left : ∀ v ∈ xs.pop, Shaped rs (layout rs t) v := by
          intro v hit; apply items v
          obtain ⟨i,inside,atI⟩ := Array.mem_iff_getElem.mp hit
          rw [Array.getElem_pop] at atI
          exact atI ▸ Array.getElem_mem _
        exact (seen.update shape (.buffer left)).put item (Fact.stored (items _ member))
      · exact ⟨_,rfl,seen⟩

end Vive.Core.Reference.FrameOccupancy.Composition
