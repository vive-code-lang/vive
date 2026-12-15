-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Domains.Storage
import Vive.Core.Reference.Typing.Pools

/-! Each initialized arena cell has a type assigned to its pool, and its payload satisfies that type. Pool uniqueness identifies the same type when the table is finished. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

open Ownership.Arena (claimVacant reserved settled)
variable {g : Env} {r : Resources}

def Assigned (r : Resources) (rs : List Record) (i : Nat) (v : Value) := ∃ t, r.pool i t ∧ Valid rs t v
def Pools (r : Resources) (rs : List Record) (m : Memory) :=
  ∀ i v, some v ∈ Destination.finish m.arenas[i]! → Assigned r rs i v

theorem Pools.extend (h : Pools r rs m) (ext : r.Extension t) : Pools t rs m := by
  intro i v mem
  obtain ⟨ty,idx,valid⟩ := h _ _ mem
  exact ⟨ty,ext.pool idx,valid⟩

theorem Pools.empty (new_ : m.arenas = ∅) : Pools r rs m := by
  intro i v mem
  rw [new_,Std.HashMap.getElem!_empty] at mem
  change some v ∈ Destination.finish #[] at mem
  simp [Destination.finish] at mem

private theorem Pools.keep (h : Pools r rs m) (same : Ownership.Arena.Unchanged m n) : Pools r rs n := by
  intro i v mem
  rw [same.1] at mem
  exact h i v mem

private theorem Pools.replace (h : Pools r rs m) (items : ∀ v, some v ∈ Destination.finish xs → Assigned r rs i v) :
    Pools r rs {m with arenas := m.arenas.insert i xs} := by
  intro j v mem
  rw [Std.HashMap.getElem!_insert] at mem
  by_cases same : i = j
  · subst j; exact items v (by simpa using mem)
  exact h j v (by simpa [same] using mem)

private theorem Pools.remove (h : Pools r rs m) (i : Nat) : Pools r rs {m with arenas := m.arenas.erase i} := by
  intro j v mem
  rw [Std.HashMap.getElem!_erase] at mem
  by_cases same : i = j
  · subst j
    simp only [beq_self_eq_true,↓reduceIte] at mem
    change some v ∈ Destination.finish #[] at mem
    simp [Destination.finish] at mem
  exact h j v (by simpa [same] using mem)

private theorem Pools.settle (h : Pools r rs m) (valid : ∀ v, x = some v → Assigned r rs i v) :
    Pools r rs {m with arenas := m.arenas.insert i (Destination.settle m.arenas[i]! j x)} := by
  apply h.replace
  rw [settled]
  exact FrameOccupancy.Composition.cells (h i) valid

private theorem Pools.destination (pools : Pools r g.records m) (h : @Typed.Realizes r g f s) (state : State g s)
    (shape : Shape g (.destination d)) (run : runOp policy s m (.destination d) = .ok out) : Pools r g.records out.mem := by
  cases d
  case prepare =>
    obtain ⟨n,_,done⟩ := Result.bind_ok run
    cases requested : Reference.request policy m n.toNat with
    | mk allow mem =>
      have store := pools.keep (Ownership.Arena.unchanged_request requested)
      cases allow <;> simp only [requested,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,bind,Except.bind,pure,Except.pure] at done <;> cases done
      · exact store
      exact store.replace (by simp [Destination.finish])
  case claim =>
    obtain ⟨i,_,next⟩ := Result.bind_ok run
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    split at done <;> try (cases done; exact pools)
    rename_i free
    cases done
    exact pools.replace (by rw [reserved (claimVacant free)]; exact pools _)
  case fill =>
    have ty := shape.1.2.2
    rw [shape.2] at ty
    obtain ⟨i,read,next⟩ := Result.bind_ok run
    have tag := h.pool (.inr (Option.some.inj ty).symm) read
    obtain ⟨_,_,next⟩ := Result.bind_ok next
    obtain ⟨_,held,done⟩ := Result.bind_ok next
    cases done
    exact pools.settle (fun _ eq => ⟨_,tag,Option.some.inj eq ▸ state.read held⟩)
  case cancel =>
    obtain ⟨_,_,next⟩ := Result.bind_ok run
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    cases done
    exact pools.settle (by simp)
  case finish =>
    obtain ⟨_,_,done⟩ := Result.bind_ok run
    cases done
    exact pools.remove _

theorem Pools.advance (pools : Pools r g.records m) (h : @Typed.Realizes r g f s) (state : State g s)
    (shape : Shape g op) (run : runOp policy s m op = .ok out) : Pools r g.records out.mem := by
  by_cases dst : ∃ d, op = .destination d
  case neg => exact pools.keep (Ownership.Arena.ordinary (fun _ eq => dst ⟨_,eq⟩) run)
  obtain ⟨d,rfl⟩ := dst
  exact pools.destination h state shape run

def Backing (g : Env) (s : Slots) (m : Memory) : Op → Prop
  | .destination (.finish _ pool) => ∀ t id, g.ty pool = .destinations t → arena s pool = .ok id →
      Occupied g.records t (Destination.finish m.arenas[id]!)
  | _ => True

theorem Pools.backing (pools : Pools r g.records m) (typed : Typed.Pools r g.records m)
    (h : @Typed.Realizes r g f s) : Backing g s m op := by
  unfold Backing
  split <;> try trivial
  intro t i kind read v mem
  obtain ⟨u,idx,valid⟩ := pools i v mem
  exact typed.unique idx (h.pool (.inl kind) read) ▸ valid

theorem State.destination (h : State g s) (shape : Shape g (.destination d))
    (store : Backing g s m (.destination d)) (run : runOp policy s m (.destination d) = .ok out) :
    Values g.records g.slots out.slots := by
  cases d
  case finish =>
    obtain ⟨pool,target⟩ := shape
    split at pool <;> try contradiction
    rename_i t kind
    rw [kind] at target
    obtain ⟨_,read,done⟩ := Result.bind_ok run
    cases done
    exact (h.values.clear _).put ((store _ _ kind read).table (Option.some.inj target).symm)
  case fill | cancel =>
    repeat' obtain ⟨_,_,run⟩ := Result.bind_ok run
    cases run
    repeat' first | exact h.values | apply Values.clear
  case prepare | claim =>
    simp only [Shape,Typing.Destination,Ticket] at shape
    first | obtain ⟨shape,_⟩ := shape | skip
    split at shape <;> try contradiction
    rename_i t kind
    obtain ⟨n,_,done⟩ := Result.bind_ok run
    try obtain ⟨_,_,done⟩ := Result.bind_ok done
    try dsimp only at done
    split at done <;> cases done <;> try exact h.values
    apply h.values.put
    rw [kind]
    exact Valid.plain rfl

end ViveProofs.Execution.Domains
