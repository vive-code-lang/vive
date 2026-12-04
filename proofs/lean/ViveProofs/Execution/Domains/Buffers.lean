-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Domains.Storage
import Vive.Core.IndexedBuffer

/-! Dense storage retains the refinements of residents over element transfer, relocation and permutation. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

open FrameOccupancy.Composition (layout)
variable {g : Env}

private theorem All.push (h : All rs t xs) (item : Valid rs t v) : All rs t (xs.push v) := by
  intro w mem
  rcases Array.mem_push.mp mem with old | rfl
  · exact h _ old
  exact item

private theorem All.pop (h : All rs t xs) : All rs t xs.pop := by
  intro v hit
  obtain ⟨i,_,eq⟩ := Array.mem_iff_getElem.mp hit
  rw [Array.getElem_pop] at eq
  exact h v (eq ▸ Array.getElem_mem _)

private theorem All.exchange (h : All rs t xs) (item : Valid rs t v)
    (swapped : IndexedBuffer.exchange xs i v = some (ys,old)) : All rs t ys ∧ Valid rs t old := by
  have perm := IndexedBuffer.exchange_perm swapped
  have all : ∀ w ∈ old::ys.toList, Valid rs t w := by
    intro w mem
    rcases List.mem_cons.mp (perm.subset mem) with rfl | prev
    · exact item
    exact h w (by simpa using prev)
  exact ⟨fun w mem => all w (.tail _ (Array.mem_toList.mpr mem)),all old (.head _)⟩

theorem State.exchange (h : State g s) (typed : Shape g (.exchange buf idx item))
    (run : runOp policy s m (.exchange buf idx item) = .ok out) : Values g.records g.slots out.slots := by
  obtain ⟨kind,elem⟩ := typed
  obtain ⟨v,live,next⟩ := Result.bind_ok run
  have data := (h.read live).children
  split at kind <;> try contradiction
  all_goals
    rename_i t ty
    rw [ty] at elem
    have e : t = g.ty item := Option.some.inj elem
    subst t
    rw [ty,layout] at data
    have full := data
    cases data <;> try contradiction
  case product vs len fields =>
    obtain ⟨i,_,done⟩ := Result.bind_ok next
    dsimp only at done
    split at done <;> try (cases done; exact h.values)
    rename_i old atI
    obtain ⟨v,held,done⟩ := Result.bind_ok done
    cases done
    have items (w) (mem : w ∈ vs) : Valid g.records (g.ty item) w := by
      obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
      have within := (List.getElem?_eq_some_iff.mp hit).1
      refine full.field ?_ hit
      rw [getElem?_pos _ _ (by omega),List.getElem_replicate]
    apply (h.values.put ?_).put (items _ (List.mem_of_getElem? atI))
    rw [ty]
    apply Valid.array _ (by simpa using len.symm)
    intro w hit
    rcases List.mem_or_eq_of_mem_set hit with prev | rfl
    · exact items w prev
    exact h.read held
  case buffer =>
    obtain ⟨_,_,next⟩ := Result.bind_ok next
    obtain ⟨⟨_,xs⟩,read,next⟩ := Result.bind_ok next
    obtain ⟨_,_,next⟩ := Result.bind_ok next
    obtain ⟨_,val,done⟩ := Result.bind_ok next
    try dsimp only at done
    split at done <;> try (cases done; exact h.values)
    rename_i moved old transition
    cases done
    obtain ⟨keep,prev⟩ := (h.buffer ty read).exchange (h.read val) transition
    exact (h.values.put (keep.buffer ty)).put prev

def dense : Op → Bool
  | .put .. | .take .. | .shrinkTo .. | .swap .. | .reverseRange .. => true
  | _ => false

theorem State.dense (h : State g s) (typed : Shape g op) (run : runOp policy s m op = .ok out)
    (kind : dense op) : Values g.records g.slots out.slots := by
  cases op <;> try contradiction
  all_goals
    simp only [Shape] at typed
    obtain ⟨⟨cap,xs⟩,read,next⟩ := Result.bind_ok run
    dsimp only at next
  case put =>
    split at next <;> try (cases next; exact h.values)
    obtain ⟨_,_,next⟩ := Result.bind_ok next
    obtain ⟨_,held,done⟩ := Result.bind_ok next
    cases done
    exact (h.values.clear _).put (((h.buffer typed read).push (h.read held)).buffer typed)
  case take =>
    split at next <;> try (cases next; exact h.values)
    rename_i old last
    cases next
    have items := h.buffer typed read
    exact (h.values.put (items.pop.buffer typed)).put (items _ (Array.mem_of_getElem? last))
  all_goals
    split at typed <;> try contradiction
    rename_i t ty
    have items := h.buffer ty read
    obtain ⟨n,_,next⟩ := Result.bind_ok next
  case shrinkTo =>
    try dsimp only at next
    split at next <;> try (cases next; exact h.values)
    cases issue : Reference.request policy m (max xs.size n.toNat) with
    | mk ok fresh =>
      cases ok <;> simp only [issue,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,pure_bind] at next <;> cases next
      · exact h.values
      exact h.values.put (items.buffer ty)
  all_goals
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    try dsimp only at done
    split at done <;> try (cases done; exact h.values)
    rename_i moved transition
    cases done
    have perm : moved.toList.Perm xs.toList := by
      first | exact IndexedBuffer.swap_perm transition | exact IndexedBuffer.reverseRange_perm transition
    exact h.values.put ((items.perm perm).buffer ty)

end ViveProofs.Execution.Domains
