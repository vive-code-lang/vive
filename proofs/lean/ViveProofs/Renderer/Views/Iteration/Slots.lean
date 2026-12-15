-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Iteration.Cells
import ViveProofs.Renderer.Views.Motion.Batch
import ViveProofs.Renderer.Views.Loans.Resumption

/-! The scoped C cells occupy the suffix of the physical frame.
    Their initializers and increments preserve the ordinary objects
    and cannot create a loan into an expiring C scope. -/
namespace ViveProofs.Renderer.Views.Iteration
open Vive C.Views
open C.Views.Iteration (put)
open Renderer.Views.Motion (Retains)
variable {s t : Slots} {vars : Vars}

def Installed (s : Slots) (base : Nat) (values : List UInt64) :=
  ∀ (i : Nat) (v : UInt64), values[i]? = some v → readWord s (base+i) = some v

def Keeps (vars : Vars) (before after : Slots) :=
  ∀ i, readWord after (vars.length+i) = readWord before (vars.length+i)

theorem Installed.keep (h : Installed s vars.length vals) (retains : Keeps vars s t) : Installed t vars.length vals :=
  fun i v ok => (retains i).trans (h i v ok)

theorem install (size : vars.length ≤ s.size) (vals : List UInt64) :
    Retains vars s (put vars s vals) ∧ Installed (put vars s vals) vars.length vals := by
  have len : (s.extract 0 vars.length).size = vars.length := by simp [Nat.min_eq_left size]
  have ordinary (i) (h : i < vars.length) : (put vars s vals)[i]? = s[i]? := by
    unfold put
    rw [Array.getElem?_append_left (by rwa [len])]
    simp [Array.getElem?_extract,Nat.min_eq_left size,h]
  have extra (i) (h : vars.length ≤ i) :
      (put vars s vals)[i]? = (vals[i-vars.length]?).map (fun x => some (.word x)) := by
    unfold put
    rw [Array.getElem?_append_right (by rwa [len]),len]
    simp
  refine ⟨⟨by simp [put,len],ordinary,?_⟩,?_⟩
  · intro i k x got
    by_cases h : i < vars.length
    · rwa [ordinary i h] at got
    · rw [extra i (by omega)] at got
      obtain ⟨_,_,eq⟩ := Option.map_eq_some'.mp got
      cases eq
  · intro i v read
    unfold readWord
    rw [extra (vars.length+i) (by omega)]
    rw [show vars.length+i-vars.length=i by omega,read]
    rfl

theorem Installed.plus {changes : List UInt64} (h : Installed s i vals) (width : changes.length = vals.length) :
    C.Views.Iteration.plus s i changes = some (vals.zipWith (· + ·) changes) := by
  induction vals generalizing changes i with
  | nil => cases changes <;> first | rfl | cases width
  | cons v vs ih =>
    cases changes with
    | nil => cases width
    | cons d ds =>
      have first : readWord s i = some v := h 0 v rfl
      have tail : Installed s (i+1) vs := by
        intro j x seen
        have := h (j+1) x seen
        rwa [show i+(j+1)=i+1+j by omega] at this
      simp [C.Views.Iteration.plus,first,ih tail (Nat.succ.inj width)]

theorem Keeps.write (h : j < vars.length) : Keeps vars s (s.set! j v) := by
  intro i
  unfold readWord
  simp [Array.set!_eq_setIfInBounds,show j ≠ vars.length+i by omega]

private theorem unaddressed {p : C.Views.Call.Operand} (i : Nat) : ¬C.Views.Loans.addressed vars (vars.length+i) p := by
  intro h
  cases p <;> try contradiction
  have hit := named_index (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2)
  simp [namedAt,List.getElem?_eq_none (Nat.le_add_right vars.length i)] at hit

theorem Keeps.restore {w : Worker} {site : C.Views.Call.Site} (placed : site.routes w.vars params = some rs) :
    Keeps w.vars s (Call.restore s t rs) := by
  intro i
  have no : ¬C.Views.Loans.touched w.vars (.call site) (w.vars.length+i) := by
    intro h
    obtain ⟨_,_,hit⟩ := List.any_eq_true.mp h
    exact unaddressed i hit
  unfold readWord
  rw [Loans.unmodified placed no]

theorem kept {b : Block} (change_ : C.Views.Update vars s b t) : Keeps vars s t := by
  intro i
  have kept {j : Nat} (v) (bound : j < vars.length) :
      readWord (s.set! j v) (vars.length+i) = readWord s (vars.length+i) := by
    simp [readWord,show j ≠ vars.length+i by omega]
  cases change_ with
  | compound bound =>
    have same := (bound (vars.length+i)).resolve_right (fun h => by have := h.2.1; omega)
    simp [readWord,same]
  | same => rfl
  | word _ put =>
    obtain ⟨_,_,pos,_,rfl⟩ := storedSlot put
    exact kept _ (scalar_bound pos)
  | view dst => exact kept _ (index_bound (Option.filter_eq_some.mp dst).1)
  | ref made =>
    obtain ⟨j,_,_,pos,_,_,_,rfl⟩ := captured made
    exact kept _ (index_bound (Option.filter_eq_some.mp pos).1)

end ViveProofs.Renderer.Views.Iteration
