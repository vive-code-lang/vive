-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Loans.Execution

/-! Paths in the logical loan graph imply paths through live descriptors.
    Logical joins may widen the set of possible parents. -/
namespace Vive.Core.Reference.Typed.Loans
open Typing

open FrameOccupancy.Composition (Earlier Projection)

def readType (t : Ty) := t matches .ref _ | .slice _

theorem read_loan {t : Ty} (ok : readType t) : t.isLoan := by cases t <;> first | contradiction | rfl

theorem read_window {t : Ty} (ok : readType t) : t.isWindow = false := by cases t <;> first | contradiction | rfl

def Projected (source : Option Value) (target : Value) := ∃ root, source = some root ∧ Projection root target

theorem projected (old : Earlier src v) (edge : Projection v w) : Projected src w := by
  rcases old with same | ⟨base,eq,path⟩
  · exact ⟨v,same,edge⟩
  · exact ⟨base,eq,.trans path edge⟩

def parents (f : Frame) (i : Nat) := (f[i]?.getD .vacant).parents

def Support (g : Env) (s : Slots) (base : Option Value) (i : Nat) :=
  (g.ty i).isLoan ∧ (readType (g.ty i) → ∀ v, s[i]! = some v → Earlier base v)

def Supported (g : Env) (s : Slots) (base : Option Value) (roots : List Nat) :=
  ∀ i ∈ roots, Support g s base i

def Links (g : Env) (f : Frame) (s : Slots) :=
  ∀ (i : Nat), readType (g.ty i) → parents f i ≠ [] →
    ∀ value, s[i]! = some value → ∀ base, Supported g s base (parents f i) → Projected base value

theorem Links.covered (h : Links g f s) (scope : Supported g s base roots)
    (path : CoveredBy (fun i => (g.ty i).isLoan) f roots i) : Support g s base i := by
  induction path
  case named hit => exact scope _ hit
  case projection loan atSlot _ ih =>
    refine ⟨loan,fun read v hit => .inr (h _ read ?_ _ hit base ?_)⟩
    · simp [parents,atSlot,SlotState.parents,LoanOrigin.roots]
    · simpa [Supported,parents,atSlot,SlotState.parents,LoanOrigin.roots] using ih
  case choices loan atSlot _ ih =>
    refine ⟨loan,fun read v hit => .inr (h _ read ?_ _ hit base ?_)⟩
    · simp [parents,atSlot,SlotState.parents,LoanOrigin.roots]
    · simpa [Supported,parents,atSlot,SlotState.parents,LoanOrigin.roots] using ih

private theorem reader_parents (h : reader a) : a.parents ≠ [] := by
  unfold reader at h
  split at h <;> first | contradiction | simp [SlotState.parents,LoanOrigin.roots]

theorem Links.weaken (h : Links g f s) (fit : Fits g f next) : Links g next s := by
  intro i read nonempty v old base scope
  rcases fit.get i with eq | ⟨_,eq,_⟩ | ⟨active,_,_,sub⟩
  · have same : parents f i = parents next i := congrArg SlotState.parents eq
    exact h i read (same.symm ▸ nonempty) v old base (same.symm ▸ scope)
  · simp [parents,eq,SlotState.parents] at nonempty
  · exact h i read (reader_parents active) v old base (fun _ hit => scope _ (sub hit))

theorem Supported.transfer (h : Supported g after base roots)
    (retained : ∀ j ∈ roots, readType (g.ty j) → ∀ v, prior[j]! = some v → after[j]! = some v) :
    Supported g prior base roots :=
  fun i hit => ⟨(h i hit).1,fun kind v eq => (h i hit).2 kind v (retained i hit kind v eq)⟩

theorem Links.same (links : Links g f s)
    (kept : ∀ i, readType (g.ty i) → parents next i = parents f i ∧ after[i]! = s[i]!) : Links g next after := by
  intro i kind ne value live base scope
  obtain ⟨ps,slot⟩ := kept i kind
  rw [ps] at scope ne
  exact links i kind ne value (slot ▸ live) base (scope.transfer (fun j _ read v input => (kept j read).2.trans input))

private theorem origin_none {a : Slot} (roots : RootsMatch g a) (ty : readType a.ty) (live : a.live) : a.origins = none := by
  have scope : a.ty.scopedRoots? g.records = none := by
    cases h : a.ty <;> rw [h] at ty <;> first | contradiction | rfl
  simp only [RootsMatch,scope] at roots
  cases eq : a.origins
  · rfl
  · have vacant := (roots (by simp [eq])).2.1
    simp [live] at vacant

theorem Links.entry (sig : Signature g) : Links g (Typing.entry g) s := by
  intro i read nonempty
  exfalso
  apply nonempty
  by_cases h : i < g.slots.size
  · have same : g.slot i = g.slots[i] := by simp [Env.slot,h]
    have roots := (declared sig h).2
    cases live : (g.slot i).live
    · simp [parents,Typing.entry,h,←same,live,SlotState.parents]
    · have none_ := origin_none roots read live
      simp [parents,Typing.entry,h,←same,live,SlotState.parents,Env.roots,origins,none_]
  · unfold parents
    rw [getElem?_neg (Typing.entry g) i (by simpa [Typing.entry] using h)]
    rfl

theorem Links.retire (h : Links g f s) : Links g (Typing.retire g f op) s := by
  apply h.same
  intro i read
  have no := read_window read
  have before := unretired (g := g) (i := i) (f := f) (op := op) (by simp [returnedWindows,no])
  exact ⟨by simp [parents,before],rfl⟩

theorem Links.unchanged (h : Links g f s) (same : ∀ i, readType (g.ty i) → Avoids i op)
    (ran : runOp policy s m op = .ok out) : Links g (result g f op out.ok) out.slots := by
  apply h.same
  intro i read
  have access := same i read
  refine ⟨?_,?_⟩
  · unfold parents; rw [context_kept i access ran]
  · rw [CallInventory.value_eq_join,physical i access ran,← CallInventory.value_eq_join]

end Vive.Core.Reference.Typed.Loans
