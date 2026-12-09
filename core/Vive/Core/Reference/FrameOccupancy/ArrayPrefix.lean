-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Dense

/-! A prefix owns just the initialized fields of an inline array. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition
open Ownership

variable {resources : Resources}

theorem Shaped.openArray (h : Shaped rs (layout rs (.array n t)) v) :
    Shaped rs (.arrayPrefix n t) v := by
  cases h with
  | @product _ xs width items =>
    simp only [List.length_replicate] at width
    refine .arrayPrefix (by omega) ?_
    intro x hit
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hit
    have pair := List.getElem_mem (l := (List.replicate n t).zip xs) (show i < ((List.replicate n t).zip xs).length by simp [width,hi])
    rw [List.getElem_zip,List.getElem_replicate,eq] at pair
    exact items _ _ pair

theorem Shaped.closeArray (h : Shaped rs (.arrayPrefix n t) (.record xs)) (full : xs.length = n) :
    Shaped rs (layout rs (.array n t)) (.record xs) := by
  cases h with
  | arrayPrefix _ items =>
    refine .product (by simp [full]) ?_
    intro ty v member
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp member
    rw [List.getElem_zip,List.getElem_replicate] at eq
    cases eq
    exact items _ (List.getElem_mem _)

theorem Shaped.pushArray (h : Shaped rs (.arrayPrefix n t) (.record xs))
    (fits : xs.length < n) (item : Shaped rs (layout rs t) v) :
    Shaped rs (.arrayPrefix n t) (.record (xs ++ [v])) := by
  cases h with
  | arrayPrefix _ items =>
    refine .arrayPrefix (by simpa using fits) ?_
    exact List.forall_mem_append.mpr ⟨items,by simpa using item⟩

theorem Shaped.popArray (h : Shaped rs (.arrayPrefix n t) (.record (xs ++ [v]))) :
    Shaped rs (.arrayPrefix n t) (.record xs) ∧ Shaped rs (layout rs t) v := by
  cases h with
  | arrayPrefix room items =>
    simp only [List.length_append,List.length_singleton] at room
    exact ⟨.arrayPrefix (by omega) (fun x mem => items x (List.mem_append_left _ mem)),items v (by simp)⟩

theorem closePrefix (read : liveAt s src = .ok v) (shape : Shaped rs (.arrayPrefix n t) v)
    (raw : runOp policy s m (.object (.closePrefix dst src n)) = .ok out) :
    (out = ⟨true,(s.set! src none).set! dst (some v),m⟩ ∧ Shaped rs (layout rs (.array n t)) v) ∨
      out = ⟨false,s,m⟩ := by
  cases shape with
  | @arrayPrefix xs _ _ room items =>
    simp only [runOp,objectOp,read,bind,Except.bind] at raw
    split at raw <;> cases raw
    · exact .inr rfl
    rename_i full
    exact .inl ⟨rfl,Shaped.closeArray (.arrayPrefix room items) (by simpa using full)⟩

theorem pushPrefix (read : liveAt s home = .ok v) (shape : Shaped rs (.arrayPrefix n t) v)
    (held : liveAt s item = .ok w) (typed : Shaped rs (layout rs t) w)
    (raw : runOp policy s m (.object (.pushPrefix home item n)) = .ok out) :
    (∃ xs, v = .record xs ∧ out = ⟨true,(s.set! item none).set! home (some (.record (xs ++ [w]))),m⟩ ∧
      Shaped rs (.arrayPrefix n t) (.record (xs ++ [w]))) ∨ out = ⟨false,s,m⟩ := by
  cases shape with
  | arrayPrefix room items =>
    simp only [runOp,objectOp,read,held,bind,Except.bind] at raw
    split at raw <;> cases raw
    · exact .inr rfl
    exact .inl ⟨_,rfl,rfl,Shaped.pushArray (.arrayPrefix room items) (by omega) typed⟩

theorem popPrefix (read : liveAt s home = .ok v) (shape : Shaped rs (.arrayPrefix n t) v)
    (raw : runOp policy s m (.object (.popPrefix home item)) = .ok out) :
    (∃ xs w, v = .record (xs ++ [w]) ∧ out = ⟨true,(s.set! home (some (.record xs))).set! item (some w),m⟩ ∧
      Shaped rs (.arrayPrefix n t) (.record xs) ∧ Shaped rs (layout rs t) w) ∨ out = ⟨false,s,m⟩ := by
  cases shape with
  | arrayPrefix room items =>
    simp only [runOp,objectOp,read,bind,Except.bind] at raw
    split at raw <;> cases raw
    · rename_i w hit
      obtain ⟨xs,rfl⟩ := List.getLast?_eq_some_iff.mp hit
      exact .inl ⟨xs,w,rfl,by simp [List.dropLast_append_of_ne_nil],
        Shaped.popArray (.arrayPrefix room items)⟩
    · exact .inr rfl

namespace ArrayPrefix

theorem began (seen : Matches rs args a s) (free : Room s dst)
    (raw : runOp policy s m (.object (.beginPrefix dst n)) = .ok out) :
    Handled rs args s m out { yes := a.set! dst (.data (.arrayPrefix n t)) } := by
  cases raw
  exact ⟨seen.put dst ⟨_,rfl,.arrayPrefix (by simp) (by simp)⟩,
    fun _ => preserved fun key => key.replace (by simp [free.2 key])⟩

private theorem retyped (seen : Matches rs args a s) (ne : src ≠ dst) (free : Room s dst)
    (read : liveAt s src = .ok v) (item : Shaped rs target v) :
    Handled rs args s m ⟨true,(s.set! src none).set! dst (some v),m⟩
      ⟨(a.set! src .vacant).set! dst (.data target),no⟩ := by
  refine ⟨(seen.put src (f := .vacant) rfl).put dst ⟨v,rfl,item⟩,fun _ => preserved fun key => ?_⟩
  have source := source_slot read
  exact key.pair (inFrame source) free.1 ne (by simp [source,free.2 key])

theorem opened (seen : Matches rs args a s) (ne : src ≠ dst) (free : Room s dst)
    (kind : a[src]!.fits (layout rs (.array n t)))
    (raw : runOp policy s m (.object (.openPrefix dst src n)) = .ok out) :
    Handled rs args s m out { yes := (a.set! src .vacant).set! dst (.data (.arrayPrefix n t)) } := by
  obtain ⟨v,read,done⟩ := Result.bind_ok raw
  cases done
  exact retyped seen ne free read (seen.value kind read).openArray

theorem closed (seen : Matches rs args a s) (ne : src ≠ dst) (free : Room s dst)
    (kind : a[src]!.kind = some (.arrayPrefix n t))
    (raw : runOp policy s m (.object (.closePrefix dst src n)) = .ok out) :
    Handled rs args s m out ⟨(a.set! src .vacant).set! dst (.data (layout rs (.array n t))),some a⟩ := by
  obtain ⟨_,read,typed⟩ := seen.operand (.inr kind)
  rcases closePrefix read typed raw with ⟨rfl,item⟩ | rfl
  · exact retyped seen ne free read item
  · exact .no seen

theorem pushed (seen : Matches rs args a s) (ne : home ≠ item) (kind : a[home]! = .data (.arrayPrefix n t))
    (cell : a[item]!.fits (layout rs t))
    (raw : runOp policy s m (.object (.pushPrefix home item n)) = .ok out) :
    Handled rs args s m out ⟨a.set! item .vacant,some a⟩ := by
  obtain ⟨_,read,typed⟩ := seen.operand (k := .arrayPrefix n t) (.inr (by rw [kind]; rfl))
  obtain ⟨_,held,value⟩ := seen.operand cell
  rcases pushPrefix read typed held value raw with ⟨_,rfl,rfl,after⟩ | rfl
  · refine ⟨?_,fun _ => preserved fun key => ?_⟩
    · simp only [Edges.observed,↓reduceIte,Array.set!_eq_setIfInBounds]
      rw [Array.setIfInBounds_comm _ _ ne.symm]
      exact (seen.update kind after).put item (f := .vacant) rfl
    · exact key.pair (inFrame (source_slot held)) (inFrame (source_slot read)) ne.symm (by
        simp [source_slot held,source_slot read,weight.append,Nat.add_comm])
  · exact .no seen

theorem popped (seen : Matches rs args a s) (ne : home ≠ item) (kind : a[home]! = .data (.arrayPrefix n t))
    (free : Room s item) (raw : runOp policy s m (.object (.popPrefix home item)) = .ok out) :
    Handled rs args s m out ⟨a.set! item (Fact.store (layout rs t)),some a⟩ := by
  obtain ⟨_,read,typed⟩ := seen.operand (k := .arrayPrefix n t) (.inr (by rw [kind]; rfl))
  rcases popPrefix read typed raw with ⟨_,_,rfl,rfl,after,value⟩ | rfl
  · exact ⟨(seen.update kind after).put item (Fact.stored value),fun _ => preserved fun key =>
      key.pair (inFrame (source_slot read)) free.1 ne (by simp [source_slot read,free.2 key,weight.append])⟩
  · exact .no seen

/-- The last initialized element is destroyed first, with no charge for the inline storage. -/
theorem release_last (xs : List Value) (v : Value) (mem : Memory) :
    release (.record (xs ++ [v])) mem = release (.record xs) (release v mem) := by
  rw [release.eq_def,release.eq_def (.record xs)]
  simp [List.foldr_append]

end ArrayPrefix
end Vive.Core.Reference.FrameOccupancy.Composition
