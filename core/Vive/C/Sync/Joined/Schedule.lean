-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Joined.Handshake

/-! A selector chooses which actor performs its next atomic interaction. Selecting a finished actor has no effect. The phase trace finishes exactly when the selector stream covers the required sequence of actors in order, allowing any number of intervening polls. -/
namespace Vive.C.Sync.Joined

open Scheduled (Note)

def sides : List Side := [.right,.right,.left,.left,.right,.right,.right]
def Phase.required (p : Phase) := sides.drop p.completed

def nextPhase : Phase → Side → Phase
  | .entry,.right => .cloned
  | .cloned,.right => .ready
  | .ready,.left => .matched
  | .matched,.left => .cancelled
  | .cancelled,.right => .observed
  | .observed,.right => .cleaned
  | .cleaned,.right => .done
  | p,_ => p

def after_ (p : Phase) (seq : List Side) := seq.foldl nextPhase p
def trace (p : Pair) (seed : UInt64) (stage : Phase) : List Side → List Note
  | [] => []
  | s::ss => ((predict p seed stage s).map Prod.fst).toList ++ trace p seed (nextPhase stage s) ss

theorem next (pred : predict p seed a s = some (v,b)) : nextPhase a s = b := by cases a <;> cases s <;> cases pred <;> rfl
theorem skip (pred : predict p seed a s = none) : nextPhase a s = a := by cases a <;> cases s <;> first | rfl | contradiction

theorem traces (p : Pair) (seed : UInt64) (done_ : after_ phase ss = .done) : Journal p seed phase (trace p seed phase ss) := by
  induction ss generalizing phase with
  | nil => cases done_; exact .done
  | cons s ss ih =>
    have tail := ih (phase := nextPhase phase s) done_
    cases pred : predict p seed phase s with
    | none =>
      rw [skip pred] at tail
      simpa [trace,pred,skip pred] using tail
    | some v =>
      obtain ⟨event,target⟩ := v
      rw [next pred] at tail
      simpa [trace,pred,next pred] using Journal.step s pred tail

theorem Journal.choices (j : Journal p seed phase xs) : ∃ ss, after_ phase ss = .done ∧ trace p seed phase ss = xs := by
  induction j with
  | done => exact ⟨[],rfl,rfl⟩
  | step s pred _ ih =>
    obtain ⟨ss,ok,log⟩ := ih
    exact ⟨s::ss,by simpa [after_,next pred] using ok,by simp [trace,pred,next pred,log]⟩

private theorem consumption (stage : Phase) (s : Side) :
    (nextPhase stage s).required = if stage.required.head? = some s then stage.required.tail else stage.required := by
  cases stage <;> cases s <;> rfl

def Covers (stage : Phase) (ss : List Side) := stage.required.Sublist ss

private theorem sublist {s : Side} : ∀ xs : List Side,
    xs.Sublist (s::ss) ↔ (if xs.head? = some s then xs.tail else xs).Sublist ss := by
  intro xs
  cases xs with
  | nil => simp
  | cons k ks =>
    by_cases eq : k = s
    · subst k; simp
    · simp only [List.head?_cons,Option.some.injEq,eq,↓reduceIte]
      constructor
      · intro h; cases h <;> first | assumption | contradiction
      · exact fun h => .cons s h

theorem covers_iff : Covers phase ss ↔ after_ phase ss = .done := by
  induction ss generalizing phase with
  | nil => cases phase <;> simp [Covers,Phase.required,Phase.completed,sides,after_]
  | cons s ss ih =>
    rw [Covers,sublist,←consumption]
    exact ih

def Fair (s : Nat → Side) := ∀ i side, ∃ j, i ≤ j ∧ s j = side
def selection (s : Nat → Side) (start count : Nat) := (List.range' start count).map s

theorem Fair.supplies (f : Fair s) (xs : List Side) (start : Nat) : ∃ n, xs.Sublist (selection s start n) := by
  induction xs generalizing start with
  | nil => exact ⟨0,.slnil⟩
  | cons x xs ih =>
    obtain ⟨i,le,rfl⟩ := f start x
    obtain ⟨n,tail⟩ := ih (i+1)
    refine ⟨(i-start)+(n+1),?_⟩
    have pos : start + (i - start) = i := by omega
    unfold selection
    rw [←List.range'_append,Nat.one_mul,pos,List.map_append]
    exact (List.Sublist.cons₂ _ tail).trans (List.sublist_append_right _ _)

theorem Fair.terminates (f : Fair s) (start : Nat) (phase : Phase) :
    ∃ n, after_ phase (selection s start n) = .done := by
  obtain ⟨n,h⟩ := f.supplies phase.required start
  exact ⟨n,covers_iff.mp h⟩

end Vive.C.Sync.Joined
