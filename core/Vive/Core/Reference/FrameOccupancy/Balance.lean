-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Transfers
import Vive.Core.Reference.FrameOccupancy.Moving
import Vive.Core.Reference.FrameOccupancy.StorageBalance

namespace Vive.Core.Reference.Ownership
open FrameOccupancy.Composition

private theorem projections (seen : Matches rs args row s) (guard : safeOp rs row op)
    (raw : runOp policy s m op = .ok out) (known : projection rs row typed op = some edges) :
    Step s m out := by
  cases op <;> try contradiction
  case scalar d op =>
    simp only [projection] at known
    split at known <;> try contradiction
    obtain ⟨v,read,done⟩ := Result.bind_ok raw
    cases v <;> cases done
    · exact unchanged _ _
    · exact trivialWrite seen guard (fun a => omitted a (seen.scalar read) ‹_›)
  case borrow =>
    obtain ⟨_,_,done⟩ := Result.bind_ok raw
    cases done
    exact trivialWrite seen guard (by simp)
  case borrowCell =>
    obtain ⟨_,_,next⟩ := Result.bind_ok raw
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    dsimp only at done
    split at done <;> try contradiction
    all_goals
      simp only [pure_bind] at done
      split at done <;> cases done
      · exact trivialWrite seen guard (by simp)
      · exact unchanged _ _

/-- A slot can receive a new payload when overwriting it loses zero assets. -/
def Room (s : Slots) (i : Nat) := i < s.size ∧ ∀ a : Asset, a.slot s[i]! = 0

def ProductPorts (s : Slots) : Op → Prop
  | .pack dst ids | .inject dst _ ids => ids.Nodup ∧ Room s dst
  | .unpack src ids | .caseOf src _ ids _ => (src::ids).Nodup ∧ ∀ i ∈ ids, Room s i
  | _ => True

private theorem room (seen : Matches rs args row s) (ok : disposable rs row[i]!) : Room s i :=
  ⟨within seen ok,fun a => omitted a (seen.slot i) ok⟩

private theorem product_ports (seen : Matches rs args row s) (guard : safeOp rs row op) : ProductPorts s op := by
  cases op <;> try trivial
  all_goals
    obtain ⟨uniq,clean⟩ := Bool.and_eq_true_iff.mp guard
    refine ⟨of_decide_eq_true uniq,?_⟩
    first | exact room seen clean | exact fun i hit => room seen (List.all_eq_true.mp clean i hit)

theorem products (seen : Matches rs args row s) (guard : ProductPorts s op)
    (raw : runOp policy s m op = .ok out) (known : aggregate rs row typed op = some edges) :
    Step s m out := by
  cases op <;> try contradiction
  case pack dst ids | inject dst _ ids =>
    obtain ⟨vs,read,done⟩ := Result.bind_ok raw
    cases done
    obtain ⟨uniq,clean⟩ := guard
    exact preserved fun a => a.pack read uniq clean.1 (clean.2 a) (by simp)
  case unpack src ids =>
    simp only [aggregate] at known
    split at known <;> try contradiction
    rename_i ts kind
    split at known <;> try contradiction
    obtain ⟨v,read,done⟩ := Result.bind_ok raw
    cases seen.value (shape := .product ts) (.inr kind) read
    cases done
    obtain ⟨uniq,clean⟩ := guard
    exact preserved fun a => a.unpack (source_slot read) (by simp) uniq (by omega)
      (fun i hit => ⟨(clean i hit).1,(clean i hit).2 a⟩)
  case caseOf src tag ids borrowed =>
    cases borrowed <;> try contradiction
    simp only [aggregate] at known
    split at known <;> try contradiction
    rename_i tags kind
    cases member : tags[tag]? <;> simp only [member,bind,Option.bind] at known
    · contradiction
    split at known <;> try contradiction
    obtain ⟨_,read,done⟩ := Result.bind_ok raw
    obtain ⟨_,held,rest⟩ := Result.bind_ok read
    cases seen.value (shape := .choice tags) (.inr kind) held with
    | choice alt body =>
      cases rest
      dsimp only at done
      split at done <;> cases done
      · exact unchanged _ _
      rename_i same
      have eq : _ = tag := beq_iff_eq.mp (by simpa using same)
      rw [eq,member] at alt
      cases alt
      cases body
      obtain ⟨uniq,clean⟩ := guard
      exact preserved fun a => a.unpack (source_slot held) (by simp) uniq (by omega)
        (fun i hit => ⟨(clean i hit).1,(clean i hit).2 a⟩)

theorem return_octets (seen : Matches rs args row s)
    (raw : runOp policy s m op = .ok out) (known : octets row op = some edges) :
    Step s m out := by
  cases op <;> try contradiction
  case returnOctets loan src edit =>
    simp only [octets] at known
    split at known <;> try contradiction
    rename_i will
    obtain ⟨⟨v,mem⟩,read,done⟩ := Result.bind_ok raw
    cases done
    obtain ⟨view,_,more⟩ := Result.bind_ok read
    obtain ⟨value,held,more⟩ := Result.bind_ok more
    have encoded (a : Asset) (bytes : ByteArray) : weight a.value (bytes.data.map Value.octet).toList = 0 := by
      apply weight.zero
      intro x hit
      obtain ⟨_,_,rfl⟩ := Array.mem_map.mp (Array.mem_toList.mp hit)
      simp
    cases edit
    · simp only [Bool.not_false,↓reduceIte,pure_bind] at more
      split at more
      all_goals
        first | obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok more; cases done | cases more
        refine ⟨Nat.le_refl _,fun a => ?_⟩
        simp only [a.replace (s := s) (i := src) (v := some v) (by rw [source_slot held])]
        cases a <;> rfl
    · have typed : row[src]! = .data (.buffer .octet) := by simpa using will
      cases seen.value (shape := .buffer .octet) (.inr (by rw [typed]; rfl)) held with
      | @buffer xs _ cap items =>
        have plain (a : Asset) : weight a.value xs.toList = 0 := by
          apply weight.zero
          intro x hit
          cases items x (Array.mem_toList.mp hit) <;> simp
        simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,pure_bind] at more
        split at more
        all_goals
          first | obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok more; cases done | cases more
          refine ⟨Nat.le_refl _,fun a => ?_⟩
          have update : a.frame (s.set! src (some (.buffer cap (m.regions[view.region]!.data.map Value.octet)))) = a.frame s := by
            apply a.replace
            simp only [source_slot held,Asset.some,Asset.buffer,plain,encoded]
          simp only [update]
          cases a <;> rfl

/-- The certificate reader screens destinations and aliases. The proof
    accounts for every asset against the actual interpreter transition. -/
theorem primitive_balance (seen : Matches rs args row s) (guard : safeOp rs row op)
    (funds : Asset.capacity.frame s ≤ m.held) (raw : runOp policy s m op = .ok out)
    (known : primitive rs d row op = some edges) : Step s m out := by
  rcases chose known with h | h
  · exact simple_balance seen guard funds raw h
  rcases chose h with h | h
  · exact projections seen guard raw h
  rcases chose h with h | h
  · exact products seen (product_ports seen guard) raw h
  rcases chose h with h | h
  · exact storage_balance seen guard raw h
  rcases chose h with h | h
  · exact sparse_balance seen guard raw h
  rcases chose h with h | h
  · exact return_octets seen raw h
  rcases chose h with h | h
  · cases op <;> try contradiction
    exact reserve_balance raw
  · exact (transfers_sound seen raw h).cost funds

end Vive.Core.Reference.Ownership
