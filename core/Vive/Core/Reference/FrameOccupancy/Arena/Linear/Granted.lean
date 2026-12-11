-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Linear.Rights
import Vive.Core.Reference.FrameOccupancy.Arena.Linear.Check

namespace Vive.Core.Reference.Ownership.Arena.Linear
open FrameOccupancy.Composition (Matches source_slot)

@[simp] theorem noInvalid (a : Stage) : expected a .invalid = 0 := by simp [expected]

variable {id : Nat} {s : Slots} {stage : Stage}

theorem Ledger.validSlot (h : Ledger stage m (plus (count d s) other)) (slot : Kind d i kind) :
    charge (current stage) (some kind) s[i]! .invalid = 0 := by
  have bound := atMost slot.1 s (current stage) .invalid
  have exact_ := h.exact_ .invalid
  simp only [noInvalid,plus,localCount,slot.2] at *
  omega

theorem opened (h : Ledger (some (i,xs)) m inventory) (t : Ty) : Opened (fun _ => t) t m i xs :=
  ⟨by simp [h.stores,known],rfl⟩

private theorem found {value : Value} (hit : s[i]! = some value) : liveAt s i = .ok value := by
  rw [CallInventory.value_eq_join] at hit
  simp only [liveAt,hit]

theorem Ledger.view (h : Ledger stage m (plus (count d s) other)) (slot : Kind d i .view)
    (live : s[i]!.isSome) :
    ∃ id xs, stage = some (id,xs) ∧ liveAt s i = .ok (.reference (.opaque "destinations" id)) := by
  have valid := h.validSlot slot
  obtain ⟨v,at_⟩ := Option.isSome_iff_exists.mp live
  rw [at_] at valid
  cases v <;> try contradiction
  case reference v =>
    cases v <;> try contradiction
    case «opaque» name id =>
      simp [charge,unit] at valid
      obtain ⟨rfl,pos⟩ := valid
      obtain ⟨⟨j,xs⟩,present,rfl⟩ := Option.map_eq_some'.mp pos
      exact ⟨_,_,present,found at_⟩

theorem Ledger.owner (h : Ledger stage m (plus (count d s) other)) (slot : Kind d i .pool)
    (live : s[i]!.isSome) :
    ∃ id xs, stage = some (id,xs) ∧ liveAt s i = .ok (.opaque "destinations" id) := by
  have valid := h.validSlot slot
  obtain ⟨v,at_⟩ := Option.isSome_iff_exists.mp live
  rw [at_] at valid
  cases v <;> try contradiction
  case «opaque» name id =>
    simp [charge,unit] at valid
    obtain ⟨rfl,pos⟩ := valid
    obtain ⟨⟨j,xs⟩,present,rfl⟩ := Option.map_eq_some'.mp pos
    exact ⟨_,_,present,found at_⟩

theorem Ledger.ticket (h : Ledger (some (id,xs)) m (plus (count d s) other)) (slot : Kind d i .ticket)
    (live : s[i]!.isSome) :
    ∃ w, s[i]! = some (.word w) ∧ xs[w.toNat]? = some .reserved := by
  have valid := h.validSlot slot
  obtain ⟨v,at_⟩ := Option.isSome_iff_exists.mp live
  rw [at_] at valid
  cases v <;> try contradiction
  case word w =>
    have bound := atMost slot.1 s (some id) (.ticket w.toNat)
    have exact_ := h.exact_ (.ticket w.toNat)
    change count d s (some id) (.ticket w.toNat) + other (some id) (.ticket w.toNat) = if reserved xs w.toNat then 1 else 0 at exact_
    simp [localCount,slot.2,at_,charge,unit] at bound
    have bit : reserved xs w.toNat = true := by
      split at exact_ <;> first | assumption | omega
    unfold reserved at bit
    split at bit <;> first | exact ⟨w,at_,by assumption⟩ | contradiction

theorem Empty.frame (empty_ : Empty row d except) (seen : Matches rs args row s) :
    ∀ k ∈ registers d, some k ≠ except → s[k]! = none := by
  intro k member away
  have hold := seen.slot k
  rw [empty_ k member away] at hold
  exact hold

theorem Ledger.closed (h : Ledger stage m (plus (count d s) other))
    (all : ∀ i ∈ registers d, s[i]! = none) (only : other = nothing) : stage = none := by
  have credit := h.exact_ .owner
  simp only [plus,only,nothing,vacant all] at credit
  cases stage <;> first | rfl | contradiction

theorem Ledger.settled (h : Ledger (some (id,xs)) m (plus (count d s) other))
    (only : other = nothing) (pool : Kind d src .pool)
    (held : liveAt s src = .ok (.opaque "destinations" id))
    (clear : ∀ i ∈ registers d, some i ≠ some src → s[i]! = none) : .reserved ∉ xs := by
  intro hit
  obtain ⟨i,cell⟩ := Array.mem_iff_getElem?.mp hit
  have amount : count d s (some id) (.ticket i) = 0 := by
    apply weight.zero
    intro j member
    by_cases here : j = src
    · simp [localCount,here,pool.2,source_slot held,charge,unit]
    · simp [localCount,clear j member (by simp [here])]
  have credit := h.exact_ (.ticket i)
  simp [plus,only,nothing,current,amount,expected,reserved,cell] at credit

theorem Ledger.access (h : Ledger stage m (plus (count d s) other))
    (alone : d.name ∈ issuers → other = nothing) (seen : Matches rs args row s)
    (checked : OperationOK issuers d row op) (t : Ty) : Access (fun _ => t) t s m op := by
  have live {k} (hit : Present row k) := FrameOccupancy.Composition.Fact.occupied (seen.slot k) hit
  cases op with
  | prepare => exact .prepare
  | finish =>
    obtain ⟨own,pool,present,spare,_⟩ := checked
    obtain ⟨_,_,rfl,held⟩ := h.owner pool (live present)
    exact .finish (opened h t) held (h.settled (alone own) pool held (spare.frame seen))
  | claim =>
    obtain ⟨view,present,_⟩ := checked
    obtain ⟨_,_,rfl,parent⟩ := h.view view (live present)
    exact .claim (opened h t) parent
  | fill =>
    obtain ⟨view,present,ticket,pending,_⟩ := checked
    obtain ⟨_,_,rfl,parent⟩ := h.view view (live present)
    exact .fill (opened h t) ⟨parent,h.ticket ticket (live pending)⟩
  | cancel =>
    obtain ⟨view,present,ticket,pending⟩ := checked
    obtain ⟨_,_,rfl,parent⟩ := h.view view (live present)
    exact .cancel (opened h t) ⟨parent,h.ticket ticket (live pending)⟩

end Vive.Core.Reference.Ownership.Arena.Linear
