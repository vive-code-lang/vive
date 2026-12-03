-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Scopes

/-! Availability and occupancy of allocated operands at the actual
    visits in the compiler's source worklist. -/
namespace ViveProofs.Typing.Producer.Residence
open Vive.Core Vive.Core.Typing

def live := every (· == .live)

theorem resident (ok : FormedBody p q plan) (sent : Issued q c t)
    (links : Links p q c) (facts : Vacancies.PrincipalFacts (env p q.decl plan) q.code values)
    (active : t pc = some row) (ready : live (env p q.decl plan) q.code pc i) : row.live[i]! = .live :=
  ((ok.closed sent links facts).1 _ _ active).sources.exactSlot (st:=.live) rfl ready

def unlocked (g : Env) (code : Array Instr) (pc root : Nat) :=
  root < g.slots.size && (List.range g.slots.size).all fun i => !(g.ty i).isExclusiveView || clear root g code pc i

def Unlocked (g : Env) (s : Frame) (root : Nat) := ∀ h ∈ s.toList.zipIdx, (g.ty h.2).isExclusiveView → root ∉ h.1.parents

theorem unheld (ok : FormedBody p q plan) (sent : Issued q c t)
    (links : Links p q c) (facts : Vacancies.PrincipalFacts (env p q.decl plan) q.code values)
    (active : t pc = some row) (ready : unlocked (env p q.decl plan) q.code pc root) :
    Unlocked (env p q.decl plan) row.live root := by
  rintro ⟨v,i⟩ mem unique parent
  have found : row.live[i]? = some v := by simpa using List.mem_zipIdx_iff_getElem?.mp mem
  obtain ⟨hi,here⟩ := Array.getElem?_eq_some_iff.mp found
  have state := (ok.closed sent links facts).1 pc row active
  have bound := state.width
  simp only [unlocked,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ready
  have free := ready.2 i (bound ▸ hi)
  simp only [unique,Bool.not_true,Bool.false_or] at free
  have clear_ := state.sources.clear ready.1 free
  rw [getElem!_pos row.live i hi,here] at clear_
  exact clear_ parent

/-- A pop writes to a vacant destination. Check whether any
    non-forgettable slot can still retain that destination. -/
def unclaimed (g : Env) (code : Array Instr) (pc root : Nat) :=
  root < g.slots.size && (List.range g.slots.size).all fun i => (g.slot i).canForget || clear root g code pc i

theorem available (ok : FormedBody p q plan) (sent : Issued q c t)
    (links : Links p q c) (facts : Vacancies.PrincipalFacts (env p q.decl plan) q.code values)
    (active : t pc = some row) (ready : unclaimed (env p q.decl plan) q.code pc root) :
    Check.Flow.AccessFacts.Free row.live root := by
  let g := env p q.decl plan
  have state := (ok.closed sent links facts).1 pc row active
  have formed := state.legal
  simp only [unclaimed,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ready
  apply Array.any_eq_false.mpr
  intro i hi bad
  have bound : i < g.slots.size := formed.1 ▸ hi
  rcases Bool.or_eq_true_iff.mp (ready.2 i bound) with can | free
  · have same : g.slots[i]! = g.slot i := by simp [Env.slot,bound,getElem!_pos g.slots i bound]
    have no := ((formed.2 _ bound).forget (same ▸ can)).2
    rw [getElem!_pos row.live i hi] at no
    have mem := (Check.PlaceLoans.retained _).mp bad
    simp [no] at mem
  have clear_ := state.sources.clear ready.1 free
  rw [getElem!_pos row.live i hi] at clear_
  exact clear_ ((Check.PlaceLoans.retained _).mp bad)

end ViveProofs.Typing.Producer.Residence
