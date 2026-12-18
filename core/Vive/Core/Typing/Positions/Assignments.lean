-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Retirement

/-! A changed slot has a producing assignment from the instruction’s
    edit list. Loan retirement edits only active readers. -/
namespace Vive.Core.Typing

private theorem written {f : Array α} (edits : List (Nat × α)) (i : Nat) :
    let next := edits.foldl (fun a p => a.setIfInBounds p.1 p.2) f
    next[i]? = f[i]? ∨ ∃ v, next[i]? = some v ∧ (i,v) ∈ edits := by
  induction edits generalizing f with
  | nil => exact .inl rfl
  | cons e edits ih =>
    obtain ⟨j,x⟩ := e
    simp only [List.foldl_cons]
    rcases ih (f := f.setIfInBounds j x) with kept | ⟨v,here,site⟩
    · by_cases eq : j = i
      · subst j
        by_cases inside : i < f.size
        · exact .inr ⟨x,by simpa [inside] using kept,.head _⟩
        exact .inl (kept.trans (by simp [Array.setIfInBounds,inside]))
      exact .inl (kept.trans (Array.getElem?_setIfInBounds_ne eq))
    exact .inr ⟨v,here,.tail _ site⟩

inductive Assignment (g : Env) (f : Frame) : Op → Bool → Nat → SlotState → Prop where
  | called {args : List Nat} {v : SlotState} (arg : (i,s) ∈ args.zip ((g.callee name).getD default).args)
      (held : capture g ((g.callee name).getD default) args i s ok = some v) : Assignment g f (.call name ts args win) ok i v
  | cleanup (clean : cleanSlot g i) : Assignment g f (.bank .cleanup) true i .vacant
  | write (member : (.write,i) ∈ (operands op).1) : Assignment g f op true i (writeState g op i)
  | take (member : (.take,i) ∈ (operands op).1) : Assignment g f op true i (takeState g f op)
  | clear (member : (.clear,i) ∈ (operands op).1) : Assignment g f op true i .vacant

variable {g : Env} {f : Frame} {i : Nat} {op : Op}

theorem Assignment.of_update (h : (i,v) ∈ updates g f op ok) : Assignment g f op ok i v := by
  unfold updates at h
  split at h
  · obtain ⟨⟨j,s⟩,member,cap⟩ := List.mem_filterMap.mp h
    obtain ⟨_,hit,eq⟩ := Option.map_eq_some.mp cap
    cases eq
    exact .called member hit
  · contradiction
  · cases ok <;> try contradiction
    obtain ⟨j,m,eq⟩ := List.mem_map.mp h
    cases eq
    exact .cleanup (List.mem_filter.mp m).2
  cases ok <;> try contradiction
  obtain ⟨⟨role,j⟩,member,store⟩ := List.mem_filterMap.mp h
  cases role <;> cases store
  all_goals first | exact .write member | exact .take member | exact .clear member

theorem result_at (g : Env) (f : Frame) (op : Op) (ok : Bool) (i : Nat) :
    (result g f op ok)[i]? = f[i]? ∨ ∃ v, (result g f op ok)[i]? = some v ∧ Assignment g f op ok i v := by
  rcases written (f := f) (updates g f op ok) i with eq | ⟨v,here,site⟩
  · exact .inl eq
  exact .inr ⟨v,here,Assignment.of_update site⟩

theorem result_untouched (others : ∀ v, (i,v) ∉ updates g f op ok) :
    (result g f op ok)[i]? = f[i]? := by
  rcases written (f := f) (updates g f op ok) i with eq | ⟨v,_,hit⟩
  · exact eq
  exact (others v hit).elim

theorem unretired (outside : i ∉ returnedWindows g) : (retire g f op)[i]? = f[i]? :=
  (retire_at g f op i).resolve_right (outside ∘ And.left)

theorem retire_data (owns : (g.ty i).isLoan = false) : (retire g f op)[i]? = f[i]? := by
  apply unretired
  intro inside
  exact Bool.noConfusion (owns.symm.trans (Check.Flow.rebases_loan (List.mem_filter.mp inside).2))

/-- Replacing the parents of a surviving descriptor preserves its occupancy. -/
theorem holds_retire : Holds (retire g f op) i true ↔ Holds f i true := by
  simp only [Holds,↓reduceIte,(retired_slots g f op).2]
  split <;> try rfl
  rename_i hit
  have read := (WindowOrigins.active_iff.mp hit.2).1
  cases prev : f[i]? <;> rw [prev] at read
  · contradiction
  rename_i v
  have old : occupied v := by cases v <;> first | rfl | contradiction
  have next : occupied (promote f (endingSlots op) i) := by
    simp only [promote,hit.2,↓reduceIte,WindowOrigins.update,Option.getD_some]
    cases WindowOrigins.sources f (endingSlots op) i <;> rfl
  exact ⟨fun _ => ⟨v,rfl,old⟩,fun _ => ⟨_,rfl,next⟩⟩

end Vive.Core.Typing
