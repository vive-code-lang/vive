-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Positions.Surviving
import Vive.Core.Reference.Typing.Loans.Execution
import Vive.Core.Reference.Typing.Loans.Direct

/-! Paths in the logical loan graph imply paths through live descriptors.
    Logical joins may widen the set of possible parents. -/
namespace Vive.Core.Reference.Typed.Loans
open Typing

open FrameOccupancy.Composition (Projection)

theorem read_loan {t : Ty} (ok : readType t) : t.isLoan := by cases t <;> first | contradiction | rfl

theorem read_window {t : Ty} (ok : readType t) : t.isWindow = false := by cases t <;> first | contradiction | rfl

def Projected (base : Value → Prop) (target : Value) := ∃ root, base root ∧ Projection root target

def Precedes (base : Value → Prop) (target : Value) := base target ∨ Projected base target

theorem projected (old : Precedes src v) (edge : Projection v w) : Projected src w := by
  rcases old with same | ⟨base,eq,path⟩
  · exact ⟨v,same,edge⟩
  · exact ⟨base,eq,.trans path edge⟩

def parents (f : Frame) (i : Nat) := (f[i]?.getD .vacant).parents

def Support (g : Env) (s : Slots) (base : Value → Prop) (i : Nat) :=
  (g.ty i).isLoan ∧ (readType (g.ty i) → ∀ v, s[i]! = some v → Precedes base v)

def Supported (g : Env) (s : Slots) (base : Value → Prop) (roots : List Nat) :=
  ∀ i ∈ roots, Support g s base i

def Link (g : Env) (f : Frame) (s : Slots) (i : Nat) :=
  readType (g.ty i) → parents f i ≠ [] →
    ∀ value, s[i]! = some value → ∀ base, Supported g s base (parents f i) → Projected base value

def Links (g : Env) (f : Frame) (s : Slots) := ∀ i, Link g f s i

/-- Selecting exactly the descriptors held by the named parents
    yields a concrete ancestor among their alternatives. -/
def Sources (g : Env) (s : Slots) (roots : List Nat) (value : Value) :=
  ∃ j ∈ roots, readType (g.ty j) ∧ s[j]! = some value

theorem Links.ancestor (links : Links g f s) (read : readType (g.ty i)) (parent : parents f i ≠ [])
    (loan : ∀ j ∈ parents f i, (g.ty j).isLoan) (live : s[i]! = some value) :
    Projected (Sources g s (parents f i)) value :=
  links i read parent _ live _ (fun j mem => ⟨loan j mem,fun ty _ held => .inl ⟨j,mem,ty,held⟩⟩)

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

theorem Links.weaken (h : Links g f s) (fit : Fits g f next) (sourced : Sourced f) : Links g next s := by
  intro i read nonempty v old base scope
  rcases fit.get i with eq | ⟨_,eq,_⟩ | ⟨active,_,_,sub⟩
  · have same : parents f i = parents next i := congrArg SlotState.parents eq
    exact h i read (same.symm ▸ nonempty) v old base (same.symm ▸ scope)
  · simp [parents,eq,SlotState.parents] at nonempty
  · apply h i read _ v old base (fun _ hit => scope _ (sub hit))
    cases cell : f[i]? with
    | none => rw [cell] at active; contradiction
    | some a =>
      rw [cell] at active
      obtain ⟨_,parent⟩ := sourced.parents cell active
      simp only [parents,cell,Option.getD_some]
      exact List.ne_nil_of_mem parent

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

theorem read_scope {t : Ty} (ty : readType t) : t.scopedRoots? rs = none := by
  cases t <;> first | contradiction | rfl

private theorem origin_none {a : Slot} (roots : RootsMatch g a) (ty : readType a.ty) (live : a.live) : a.origins = none := by
  simp only [RootsMatch,read_scope ty] at roots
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
    have roots := (sig.declared h).2
    cases live : (g.slot i).live
    · simp [parents,Typing.entry,h,←same,live,SlotState.parents]
    · have none_ := origin_none roots read live
      simp [parents,Typing.entry,h,←same,live,SlotState.parents,Env.roots,origins,none_]
  · unfold parents
    rw [getElem?_neg (Typing.entry g) i (by simpa [Typing.entry] using h)]
    rfl

private theorem shared_loan {g : Env} (h : WindowOrigins.shared g.slots i) : (g.ty i).isLoan := by
  change (g.ty i matches .ref _) = true at h
  cases t : g.ty i <;> rw [t] at h <;> first | rfl | contradiction

private theorem shared_path {g : Env} (h : CoveredBy (WindowOrigins.shared g.slots) f roots i) :
    CoveredBy (fun j => (g.ty j).isLoan) f roots i := by
  induction h with
  | named mem => exact .named mem
  | projection ref at_ _ ih => exact .projection (shared_loan ref) at_ ih
  | choices ref at_ _ ih => exact .choices (shared_loan ref) at_ ih

theorem Links.retire (h : Links g f s) (r : Retirable g f op) : Links g (Typing.retire g f op) s := by
  intro i read ne v held base scope
  rcases retire_at g f op i with same | ⟨member,updated⟩
  · simp only [parents,same] at scope ne
    exact h i read ne _ held _ scope
  rw [parents,updated,Option.getD_some] at scope ne
  by_cases on : WindowOrigins.active f (endingSlots op) i
  · have shared : WindowOrigins.shared g.slots i := by
      have mark := (List.mem_filter.mp member).2
      unfold Check.Flow.rebases at mark
      have no : (g.slot i).ty.isWindow = false := read_window read
      simp only [no,Bool.false_and,Bool.false_or] at mark
      exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp mark).1).1
    have ok := r.relocatable _ member on
    simp only [WindowOrigins.checkedSources,shared,Bool.not_true,Bool.false_or] at ok
    split at ok <;> try contradiction
    rename_i covered
    rw [(promoted on).2] at scope
    obtain ⟨j,mem,_⟩ := List.any_eq_true.mp (WindowOrigins.active_iff.mp on).2.1
    apply h i read (List.ne_nil_of_mem mem) _ held _
    intro k edge
    exact h.covered scope (shared_path (CoveredBy.accepts_sound (List.all_eq_true.mp (Bool.and_eq_true_iff.mp covered).2 k edge)))
  rw [inactive on] at scope ne
  exact h i read ne _ held _ scope

theorem Links.unchanged (h : Links g f s) (same : ∀ i, readType (g.ty i) → Avoids i op)
    (ran : runOp policy s m op = .ok out) : Links g (result g f op out.ok) out.slots := by
  apply h.same
  intro i read
  have access := same i read
  refine ⟨?_,?_⟩
  · unfold parents; rw [context_kept i access ran]
  · rw [Slots.read_congr (physical i access ran)]

end Vive.Core.Reference.Typed.Loans
