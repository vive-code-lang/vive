-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Fairness.Selection

/-! # The recurring turn assigned to a path

    The root decision occupies the low bit, followed by each
    deeper choice. Returning siblings can advance the next visit.
    While all siblings are live, the assigned residue describes
    exactly the selected turns. -/
namespace ViveProofs.Concurrency.Fairness
open Vive.Core Reference
open Scheduler (Activation Task World)
open Vive.Compiler.Correspondence.Scheduling
open Routing (subtree clean)

def lane : List Bool → Nat
  | [] => 0
  | b::path => 2 * lane path + b.toNat

theorem lane_lt (path : List Bool) : lane path < period path := by
  induction path with
  | nil => decide
  | cons b rest ih => cases b <;> simp [lane,period_cons] <;> omega

def scheduled (path : List Bool) (round : Nat) := lane path + period path * round

theorem scheduled_cons : scheduled (b::path) round = 2 * scheduled path round + b.toNat := by
  simp only [scheduled,period_cons,lane,Nat.mul_assoc,Nat.mul_add]
  omega

theorem scheduled_mod : scheduled path k % period path = lane path := by
  rw [scheduled,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (lane_lt path)]

private theorem left (live : phase l = .live) (other : clean r) : turn (2*i) l r = .child .left := by
  have := Routing.nonfault other
  cases h : phase r <;> simp_all [turn,choose]

private theorem right (live : phase r = .live) (other : clean l) : turn (2*i+1) l r = .child .right := by
  have := Routing.nonfault other
  cases h : phase l <;> simp_all [turn,choose]

theorem assigned (safe : clean t) (here : subtree path t = some child) (live : phase child = .live) (k : Nat) :
    Picks (scheduled path k) path t := by
  induction path generalizing t with
  | nil => trivial
  | cons b path ih =>
    cases t <;> try contradiction
    rename_i a f cut l r
    rw [scheduled_cons]
    cases b
    · refine ⟨left (Routing.onPath here live) safe.2,?_⟩
      simpa using ih safe.1 here
    · refine ⟨right (Routing.onPath here live) safe.1,?_⟩
      change Picks ((2 * scheduled path k + 1) / 2) path r
      rw [show (2 * scheduled path k + 1) / 2 = scheduled path k by omega]
      exact ih safe.2 here

theorem selects (safe : clean t) (here : subtree path t = some child) (live : phase child = .live)
    (residue : i % period path = lane path) : Picks i path t := by
  have := assigned safe here live (i / period path)
  rwa [scheduled,←residue,Nat.mod_add_div] at this

/-- Each fork along this path still has two unfinished children. -/
def Busy : List Bool → Task → Prop
  | [],_ => True
  | b::path, .joining _ _ _ l r => phase l = .live ∧ phase r = .live ∧ Busy path (if b then r else l)
  | _,_ => False

instance busyDecidable : (path : List Bool) → (t : Task) → Decidable (Busy path t)
  | [],_ => isTrue True.intro
  | _::_,.active _ | _::_,.returned .. => isFalse id
  | b::path,.joining _ _ _ l r =>
    letI := busyDecidable path (if b then r else l)
    inferInstanceAs (Decidable (phase l = .live ∧ phase r = .live ∧ Busy path (if b then r else l)))

private theorem Picks.round (picked : Picks i path t) (busy : Busy path t) : ∃ k, i = scheduled path k := by
  induction path generalizing i t with
  | nil => exact ⟨i,by simp [scheduled,period,lane]⟩
  | cons b path ih =>
    cases t <;> try contradiction
    rename_i a f cut l r
    obtain ⟨lp,rp,rest⟩ := busy
    cases b <;> obtain ⟨k,eq⟩ := ih picked.2 rest <;>
      have direction := picked.1 <;> simp [turn,choose,lp,rp] at direction <;>
      refine ⟨k,?_⟩ <;> simp [scheduled_cons] <;> omega

theorem Busy.exact (busy : Busy path t) (safe : clean t) (here : subtree path t = some child) (live : phase child = .live) :
    Picks i path t ↔ i % period path = lane path := by
  constructor
  · intro picked
    obtain ⟨_,rfl⟩ := picked.round busy
    exact scheduled_mod
  · exact selects safe here live

/-- Starting just after the assigned turn, a busy path has to
    wait at least a full period for its next visit. -/
theorem Busy.tight (busy : Busy path t) (picked : Picks (lane path + 1 + wait) path t) :
    period path ≤ wait + 1 := by
  obtain ⟨k,h⟩ := picked.round busy
  unfold scheduled at h
  cases k
  · simp at h
    omega
  · rw [Nat.mul_succ] at h
    omega

def round (path : List Bool) (start : Nat) :=
  let k := start / period path
  if start % period path ≤ lane path then k else k+1

theorem scheduled_range (path : List Bool) (start : Nat) :
    start ≤ scheduled path (round path start) ∧ scheduled path (round path start) < start + period path := by
  have bound := lane_lt path
  have pos := Nat.mod_lt start (show 0 < period path by omega)
  have total := Nat.mod_add_div start (period path)
  unfold round scheduled
  dsimp only
  split <;> try simp only [Nat.mul_succ]
  all_goals omega

def Covers (path : List Bool) (ticks : List Nat) := ∃ i ∈ ticks, i % period path = lane path

theorem ascending (path : List Bool) (start : Nat) : Covers path (List.range' start (period path)) := by
  obtain ⟨lo,hi⟩ := scheduled_range path start
  exact ⟨scheduled path (round path start),List.mem_range'.mpr ⟨scheduled path (round path start) - start,by omega,by omega⟩,scheduled_mod⟩

end ViveProofs.Concurrency.Fairness
