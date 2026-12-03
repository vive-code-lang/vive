-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Simple
import Vive.Core.Reference.FrameOccupancy.Arena.Store

/-! A destination ticket has a word representation. At finish the
    indexed payload comes from the arena, so its element type depends
    on the backing store as well as the incoming frame. -/
namespace Vive.Core.Reference.Typed
open Typing
open FrameOccupancy.Composition (layout Shaped)

variable {resources : Resources}

/-- Every initialized cell of the pool being returned has its declared
    element type. The other destination instructions use only slot shapes. -/
def Backing [Resources] (g : Env) (s : Slots) (m : Memory) : Op → Prop
  | .destination (.finish _ pool) => ∀ t id, g.ty pool = .destinations t → arena s pool = .ok id →
      Ownership.Arena.Typed g.records t m.arenas[id]!
  | _ => True

def Mints [Resources] (g : Env) (m : Memory) (op : Op) (ok : Bool) :=
  ∀ d n t, op = .destination (.prepare d n) → g.ty d = .destinations t → ok → Resources.pool m.nextArena t

theorem Realizes.destination (h : Realizes g f s) (shape : Typing.Destination g op)
    (ran : runOp policy s m (.destination op) = .ok out) (pass : out.ok)
    (store : Backing g s m (.destination op)) (mint : Mints g m (.destination op) out.ok) :
    Realizes g (result g f (.destination op) true) out.slots := by
  cases op <;> reduce_writes
  case prepare d n =>
    simp only [Typing.Destination] at shape
    split at shape <;> try contradiction
    rename_i t kind
    obtain ⟨size, _, req⟩ := Result.bind_ok ran
    have minted := mint _ _ _ rfl kind pass
    cases supplied : Reference.request policy m size.toNat with
    | mk allowed after =>
      cases allowed <;> simp only [supplied, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        bind, Except.bind, pure, Except.pure] at req <;> cases req
      · contradiction
      have same := (Ownership.Arena.unchanged_request supplied).2
      exact h.write (writeState_occupied _ _ _) (by rw [kind]; exact .pool (same.symm ▸ minted))
  case claim d v i =>
    have target := shape.1
    split at target <;> try contradiction
    rename_i t kind
    obtain ⟨_, _, next⟩ := Result.bind_ok ran
    obtain ⟨_, _, done⟩ := Result.bind_ok next
    split at done <;> cases done <;> try contradiction
    exact h.write (writeState_occupied _ _ _) (by rw [kind]; exact .word)
  case fill view ticket item =>
    obtain ⟨_, _, next⟩ := Result.bind_ok ran
    obtain ⟨_, _, more⟩ := Result.bind_ok next
    obtain ⟨_, _, done⟩ := Result.bind_ok more
    cases done
    by_cases same : ticket = item
    · subst item
      exact (h.clear ticket).clear ticket
    · rw [Array.setIfInBounds_comm _ _ (Ne.symm same)]
      exact (h.clear ticket).clear item
  case cancel =>
    obtain ⟨_, _, next⟩ := Result.bind_ok ran
    obtain ⟨_, _, done⟩ := Result.bind_ok next
    cases done
    exact h.clear _
  case finish d src =>
    obtain ⟨pool, toSlot⟩ := shape
    split at pool <;> try contradiction
    rename_i t kind
    rw [kind] at toSlot
    have target : g.ty d = .slots t := (Option.some.inj toSlot).symm
    obtain ⟨id, receipt, done⟩ := Result.bind_ok ran
    cases done
    have items := store t id kind receipt
    exact (h.clear src).write (writeState_occupied _ _ _) (by
      rw [target]
      exact .indexed items (Ownership.Arena.count _).symm)

end Vive.Core.Reference.Typed
