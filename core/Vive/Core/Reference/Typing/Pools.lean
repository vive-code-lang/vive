-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Destinations
import Vive.Core.Reference.FrameOccupancy.Memory

/-! A pool issued at prepare acquires its declared element type. Claims
    preserve the initialized cells, fills add a typed payload, and finish
    reads only payloads of the original type. An allocation extends the
    interpretation of pool IDs in every saved caller. -/
namespace Vive.Core.Reference

def Resources.allocate (r : Resources) (id : Nat) (t : Ty) : Resources :=
  {r with pool := fun i ty => r.pool i ty ∨ (i = id ∧ ty = t)}

theorem Resources.extend_allocate (r : Resources) (id : Nat) (t : Ty) : r.Extension (r.allocate id t) :=
  ⟨fun h => h, fun h => h, fun h => .inl h⟩

namespace Typed
open Typing
open FrameOccupancy.Composition (Shaped layout)

structure Pools (r : Resources) (rs : List Record) (m : Memory) : Prop where
  issued : ∀ {i t}, r.pool i t → i < m.nextArena
  unique : ∀ {i t u}, r.pool i t → r.pool i u → t = u
  typed : ∀ {i t}, r.pool i t → @Ownership.Arena.Typed r rs t m.arenas[i]!

variable {r : Resources}

theorem Pools.empty (empty : ∀ i t, ¬r.pool i t) : Pools r rs m :=
  ⟨fun h => (empty _ _ h).elim, fun h _ => (empty _ _ h).elim, fun h => (empty _ _ h).elim⟩

theorem Pools.keep (h : Pools r rs m) (same : Ownership.Arena.Unchanged m n) : Pools r rs n :=
  ⟨fun k => same.2.symm ▸ h.issued k, h.unique, fun k => same.1.symm ▸ h.typed k⟩

private theorem Pools.replace (h : Pools r rs m) (tag : r.pool i t) (items : Ownership.Arena.Typed rs t xs) :
    Pools r rs {m with arenas := m.arenas.insert i xs} := by
  refine ⟨h.issued, h.unique, ?_⟩
  intro j ty held
  rw [Std.HashMap.getElem!_insert]
  by_cases eq : i = j
  · subst j
    cases h.unique tag held
    simpa using items
  · simpa [eq] using h.typed held

private theorem Pools.remove (h : Pools r rs m) (i : Nat) : Pools r rs {m with arenas := m.arenas.erase i} := by
  refine ⟨h.issued, h.unique, ?_⟩
  intro j ty held
  rw [Std.HashMap.getElem!_erase]
  by_cases eq : i = j
  · subst j
    simp only [beq_self_eq_true, ↓reduceIte]
    change Ownership.Arena.Typed rs ty #[]
    simp [Ownership.Arena.Typed, Destination.finish]
  · simpa [eq] using h.typed held

private theorem Pools.allocate (h : Pools r rs m) (ty : Ty) (size : Nat) :
    Pools (r.allocate m.nextArena ty) rs
      {m with nextArena := m.nextArena + 1, arenas := m.arenas.insert m.nextArena (Array.replicate size .vacant)} := by
  have fresh {i t} (prior : r.pool i t) : m.nextArena ≠ i := Nat.ne_of_gt (h.issued prior)
  constructor
  · rintro i t (tag | ⟨rfl, _⟩)
    · exact Nat.lt_succ_of_lt (h.issued tag)
    · exact Nat.lt_succ_self _
  · rintro i t u (x | ⟨idx, rfl⟩) (y | ⟨same, rfl⟩)
    · exact h.unique x y
    · exact (fresh x same.symm).elim
    · exact (fresh y idx.symm).elim
    · rfl
  · rintro i t (tag | ⟨rfl, rfl⟩)
    · simp only [Std.HashMap.getElem!_insert, beq_iff_eq, fresh tag, ↓reduceIte]
      exact fun v hit => (h.typed tag v hit).extend (r.extend_allocate _ _)
    · simp [Ownership.Arena.Typed, Destination.finish, Std.HashMap.getElem!_insert]

theorem Realizes.pool {id : Nat} (frame : Realizes g f s) (ty : g.ty i = .destinations t ∨ g.ty i = .ref (.destinations t))
    (get : arena s i = .ok id) : r.pool id t := by
  obtain ⟨v, held, result⟩ := Result.bind_ok get
  have shape := (frame.slot i).typed v (FrameOccupancy.Composition.source_slot held)
  rcases ty with kind | kind <;> rw [kind] at shape
  · cases shape with | pool issued => cases result; exact issued
  · cases shape with
    | reference parent =>
      cases parent with | pool issued => cases result; exact issued

theorem Pools.backing (h : Pools r g.records m) (st : Realizes g f s) : Backing g s m op := by
  unfold Backing
  split
  · exact fun _ _ kind read => h.typed (st.pool (.inl kind) read)
  · trivial

structure Pools.Change (before after : Resources) (g : Env) (m : Memory) (op : Op) (out : Effect) : Prop where
  extends_ : before.Extension after
  text : after.text = before.text
  bytes : after.bytes = before.bytes
  issued : @Mints after g m op out.ok
  pools : Pools after g.records out.mem

private theorem Pools.retained (h : Pools r g.records out.mem) (mints : Mints g m op out.ok) :
    ∃ after, Pools.Change r after g m op out :=
  ⟨r, .refl r, rfl, rfl, mints, h⟩

private theorem ticket_pool (ok : Ticket g t v) : ∃ ty, g.ty v = .ref (.destinations ty) := by
  obtain ⟨shape, _, rel⟩ := ok
  split at shape <;> try contradiction
  rename_i ty eq
  rw [eq] at rel
  exact ⟨ty, (Option.some.inj rel).symm⟩

private theorem Pools.destination (h : Pools r g.records m) (st : Realizes g f s) (kind : Typing.Destination g op)
    (ran : runOp policy s m (.destination op) = .ok out) :
    ∃ after, Pools.Change r after g m (.destination op) out := by
  cases op
  case prepare dst count =>
    simp only [Typing.Destination] at kind
    split at kind <;> try contradiction
    rename_i t eq
    obtain ⟨n, _, done⟩ := Result.bind_ok ran
    cases requested : Reference.request policy m n.toNat with
    | mk allow mem =>
      have same := Ownership.Arena.unchanged_request requested
      have store := h.keep same
      cases allow <;> simp only [requested, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        bind, Except.bind, pure, Except.pure] at done <;> cases done
      · apply Pools.retained store
        intro _ _ _ _ _ ok; contradiction
      · refine ⟨_, r.extend_allocate mem.nextArena t, rfl, rfl, ?_, store.allocate t n.toNat⟩
        intro d n ty op matched _
        cases op
        rw [eq] at matched
        cases matched
        exact .inr ⟨same.2.symm, rfl⟩
  case claim =>
    obtain ⟨ty, view⟩ := ticket_pool kind
    obtain ⟨i, read, step⟩ := Result.bind_ok ran
    have tag := st.pool (.inr view) read
    obtain ⟨_, _, done⟩ := Result.bind_ok step
    split at done <;> cases done
    · rename_i free
      refine Pools.retained (h.replace tag ?_) (by intro _ _ _ bad; cases bad)
      unfold Ownership.Arena.Typed
      rw [Ownership.Arena.reserved (Ownership.Arena.claimVacant free)]
      exact h.typed tag
    · exact Pools.retained h (by intro _ _ _ bad; cases bad)
  case fill slot ticket item =>
    have view := kind.1.2.2
    rw [kind.2] at view
    obtain ⟨i, read, step⟩ := Result.bind_ok ran
    have tag := st.pool (.inr (Option.some.inj view).symm) read
    obtain ⟨idx, _, step⟩ := Result.bind_ok step
    obtain ⟨v, live, done⟩ := Result.bind_ok step
    cases done
    have val := (st.slot item).typed v (FrameOccupancy.Composition.source_slot live)
    have cells := (h.typed tag).settle (i := idx.toNat) (some v) (fun _ e => Option.some.inj e ▸ val)
    exact Pools.retained (h.replace tag cells) (by intro _ _ _ bad; cases bad)
  case cancel =>
    obtain ⟨ty, view⟩ := ticket_pool kind
    obtain ⟨i, read, step⟩ := Result.bind_ok ran
    have tag := st.pool (.inr view) read
    obtain ⟨idx, _, done⟩ := Result.bind_ok step
    cases done
    have cells := (h.typed tag).settle (i := idx.toNat) none (by simp)
    exact Pools.retained (h.replace tag cells) (by intro _ _ _ bad; cases bad)
  case finish =>
    obtain ⟨i, _, done⟩ := Result.bind_ok ran
    cases done
    exact Pools.retained (h.remove i) (by intro _ _ _ bad; cases bad)

/-- Every successful interpreter transition extends the original resource
    assignment only at the new pool ID. A refusal yields the old assignment. -/
theorem Pools.advance (h : Pools r g.records m) (st : Realizes g f s) (shape : Typing.Shape g op)
    (ran : runOp policy s m op = .ok out) : ∃ after, Pools.Change r after g m op out := by
  by_cases pool : ∃ dst, op = .destination dst
  · obtain ⟨dst, rfl⟩ := pool
    exact h.destination st shape ran
  have kept := h.keep (Ownership.Arena.ordinary (fun _ eq => pool ⟨_, eq⟩) ran)
  exact Pools.retained kept (fun _ _ _ eq => (pool ⟨_, eq⟩).elim)

theorem Backing.extend {a b : Resources} (h : @Backing a g s m op) (weak : a.Extension b) : @Backing b g s m op := by
  unfold Backing at *
  split at h <;> try trivial
  exact fun t i ty hit v member => (h t i ty hit v member).extend weak

end Typed
end Vive.Core.Reference
