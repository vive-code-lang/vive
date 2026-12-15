-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ScalarInputs
import Vive.Core.Typing.Aliases
import Vive.Core.IR.Traversal

namespace Vive.Core.ScalarInputs
open Typing

private def writes (op : Op) : List Nat :=
  op.foldOperands [] (fun xs r j => if readOrForward r then xs else xs ++ [j]) (fun xs _ => xs)

private def note (i : Nat) : StateM (List Nat) Nat := fun xs => (i,xs ++ [i])

private theorem notes (js xs : List Nat) : ((js.mapM note).run xs).2 = xs ++ js := by
  induction js generalizing xs with
  | nil => simp
  | cons j js ih =>
    rw [List.mapM_cons]
    change ((js.mapM note).run (xs ++ [j])).2 = _
    rw [ih,List.append_assoc]
    rfl

private def pass (x : α) : StateM (List Nat) α := pure x

private theorem passes (js : List α) (xs : List Nat) : ((js.mapM pass).run xs).2 = xs := by
  induction js with
  | nil => rfl
  | cons _ js ih =>
    rw [List.mapM_cons]
    exact ih

/-- Stores update memory behind a descriptor while preserving the descriptor itself. -/
def backingStore : Op → Option Nat
  | .byteStore j .. | .object (.write j ..) => some j
  | _ => none

def stored : Instr → Option Nat
  | .step op .. => backingStore op
  | _ => none

private def changed (op : Op) :=
  match backingStore op with
  | some j => [j]
  | none => (written true op).getD []

private theorem footprint (op : Op) (known : (written true op).isSome) :
    writes op ⊆ changed op := by
  cases op <;> first | exact fun _ x => x | contradiction | skip
  case destination e | scalar _ e =>
    cases e <;> first | exact fun _ x => x | contradiction | skip
  case host e =>
    cases e <;> try exact fun _ x => x
    rename_i d home rows
    change ((rows.mapM pass).run [d]).2 ⊆ [d]
    simp [passes]
  case object e | protocol e =>
    cases e <;> first | exact fun _ x => x | contradiction | skip
  case fillRange _ first _ _ => cases first <;> exact fun _ h => h
  case openWindow w =>
    obtain ⟨d,a,x,n,series⟩ := w
    cases series <;> exact fun _ h => h
  case restore _ _ _ _ edit =>
    cases edit <;> first | exact fun _ x => x | exact List.nil_subset _ | skip
  case relateRefs f d a b =>
    change [d] ⊆ [a,b,d]
    simp
  case compactOpen d a _ | cellStorage d a _ =>
    change [d,a] ⊆ [a,d]
    intro x h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
    exact h.symm
  case endLoans js =>
    change ((js.mapM note).run []).2 ⊆ js
    simp [notes]
  case pack d fields | unpack d fields | inject d _ fields =>
    change ((fields.mapM note).run [d]).2 ⊆ d :: fields
    simp [notes]
  case caseOf d _ fields borrowed =>
    cases borrowed
    · change ((fields.mapM note).run [d]).2 ⊆ d :: fields
      simp [notes]
    · change ((fields.mapM note).run []).2 ⊆ fields
      simp [notes]
  case openScalar d _ args =>
    change ((args.mapM (OpenArg.traverse pass)).run [d]).2 ⊆ [d]
    simp [OpenArg.reads_state,passes]
  case fromWords d words =>
    change ((words.mapM pass).run [d]).2 ⊆ [d]
    simp [passes]
  case call n ts args windows =>
    change ((windows.mapM pass).run ((args.mapM pass).run []).2).2 ⊆ args
    simp [passes]

private theorem reads (op : Op) (absent : i ∉ writes op) :
    ∀ v ∈ (operands op).1, v.2 = i → readOrForward v.1 := by
  revert absent
  unfold operands writes
  apply Operation.foldOperands_rel op (fun (xs : List Nat) (vs : List (IR.Role × Nat) × List Nat) =>
    i ∉ xs → ∀ v ∈ vs.1, v.2 = i → readOrForward v.1)
  · simp
  · intro role j xs vs prev done v mem at_
    rcases List.mem_cons.mp mem with rfl | old
    · by_cases bad : readOrForward role
      · exact bad
      simp [bad,show j = i from at_] at done
    apply prev _ _ old at_
    split at done <;> simp_all
  · intro a _ _ prev
    cases a <;> exact prev

private theorem unknown (op : Op) (h : written true op = none) (disjoint : SlotUse.disjoint i op) : i ∉ writes op := by
  unfold SlotUse.disjoint at disjoint
  split at disjoint <;> try contradiction
  obtain ⟨_, disjoint⟩ := Bool.and_eq_true_iff.mp disjoint
  revert disjoint
  unfold writes
  apply Operation.foldOperands_rel op (fun (a : Bool) (xs : List Nat) => a = true → i ∉ xs)
  · simp
  · intro role j a xs prev done
    simp only [Bool.and_eq_true,bne_iff_ne] at done
    split <;> simp [prev done.1,Ne.symm done.2]
  · intro arg a xs prev done
    simp only [Bool.and_eq_true] at done
    exact prev done.1

theorem scalar_keeps (noView : ty.isView = false)
    (separate : backingStore op ≠ some i)
    (h : primitiveKeeps i op) : Keeps d i ty (.step op y no) := by
  simp only [Keeps,noView,Bool.false_eq_true,↓reduceIte]
  constructor
  · intro cleanup
    split at cleanup <;> contradiction
  apply reads op
  unfold primitiveKeeps at h
  cases eq : written true op with
  | none => exact unknown op eq (by simpa only [eq] using h)
  | some slots =>
    intro mem
    have changed := footprint op (by simp [eq]) mem
    unfold ScalarInputs.changed at changed
    split at changed
    · rename_i j store
      exact separate (by rw [List.mem_singleton.mp changed, store])
    · simpa [eq,List.contains_iff_mem] using (show i ∉ slots from by simpa [eq] using h)
        (by simpa [eq] using changed)

theorem bank_keeps (noView : ty.isView = false) (safe : bankKeeps d cmd i) :
    Keeps d i ty (.step (.bank cmd) y no) := by
  simp only [Keeps,noView,Bool.false_eq_true,↓reduceIte]
  constructor
  · cases cmd <;> first | exact fun _ => safe | simp
  apply reads
  cases cmd <;> simp [bankKeeps] at safe
  case cleanup | save => exact List.not_mem_nil
  case restore dst _ | copy dst _ _ _ _ | views dst _ =>
    change i ∉ [dst]
    simp [safe]

theorem call_keeps (noView : ty.isView = false) : Keeps d i ty (.step (.call name ts args windows) y no) := by
  simp only [Keeps,noView,Bool.false_eq_true,↓reduceIte]
  refine ⟨fun h => by contradiction,reads _ ?_⟩
  change i ∉ ((windows.mapM pass).run ((args.mapM pass).run []).2).2
  simp [passes]

end Vive.Core.ScalarInputs

