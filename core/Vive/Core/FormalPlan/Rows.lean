-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.FormalPlan
import Vive.Analysis.Indexed
import Vive.Analysis.Indexed.Entries

/-! One row per input. An absent row rules out keeping the slot.
    Every forwarded argument adds a required callee position. -/
namespace Vive.Core.FormalPlan

abbrev Uses (α : Type) := Array (Option (List (α × Nat)))
abbrev Rows := Uses String

@[inline] private def pass (name : α) (window : Nat → Bool) (slots : Uses α) (pos : Nat × Nat) :=
  let (a,j) := pos
  match slots[a]? with
  | some (some needs) => slots.set! a (if window j then none else some ((name,j) :: needs))
  | _ => slots

@[inline] def forward (name : α) (window : Nat → Bool) (slots : Uses α) (args : List Nat) :=
  Analysis.Indexed.foldl args slots fun rows j a => pass name window rows (a,j)

/-- Keep a single fold across instruction footprints when specializing the call rule. -/
@[noinline] def clearWritten (slots : Uses α) (changed : List Nat) :=
  changed.foldl (fun rows i => rows.setIfInBounds i none) slots

/-- Without a write footprint no position can qualify. -/
@[inline] def applyWrites (slots : Uses α) (changed : Option (List Nat)) :=
  changed.elim #[] (clearWritten slots)

namespace Rows

def Ready (p : Edge → Prop) (xs : Rows) (i : Nat) :=
  ∃ uses, xs[i]? = some (some uses) ∧ ∀ k ∈ uses, p k

theorem process (step : Rows → α → Rows) (keep : α → Prop)
    (ok : ∀ xs ins, Ready p (step xs ins) i ↔ Ready p xs i ∧ keep ins) (xs : Rows) (code : List α) :
    Ready p (code.foldl step xs) i ↔ Ready p xs i ∧ ∀ ins ∈ code, keep ins := by
  induction code generalizing xs with
  | nil => simp
  | cons ins rest ih => rw [List.foldl_cons,ih,ok,List.forall_mem_cons,and_assoc]

private def Send (p : Edge → Prop) (i : Nat) (name : String) (window : Nat → Bool) (actual : Nat × Nat) :=
  actual.1 = i → p (name,actual.2) ∧ window actual.2 = false

private theorem passed (a : Nat × Nat) :
    Ready p (pass name w xs a) i ↔ Ready p xs i ∧ Send p i name w a := by
  obtain ⟨x,j⟩ := a
  unfold pass
  dsimp only
  by_cases eq : x = i
  · subst x
    cases e : xs[i]? with
    | none => simp [Ready,e]
    | some v =>
      cases v
      · simp [Ready,e]
      have bound := (Array.getElem?_eq_some_iff.mp e).1
      cases ok : w j <;> simp [ok,Ready,Send,Array.set!_eq_setIfInBounds,e,bound,
        -Prod.forall,-List.mem_cons,List.forall_mem_cons,and_comm]
  · split <;> simp [Send,Ready,Array.set!_eq_setIfInBounds,eq]

theorem disabled (xs : Rows) :
    Ready p (xs.setIfInBounds j none) i ↔ Ready p xs i ∧ i ≠ j := by
  unfold Ready
  simp only [Array.getElem?_setIfInBounds]
  by_cases e : j = i
  · subst j
    by_cases h : i < xs.size <;> simp [h]
  · simp [e,Ne.symm e]

theorem drop (changed : List Nat) (xs : Rows) :
    Ready p (changed.foldl (fun rows i => rows.setIfInBounds i none) xs) i ↔ Ready p xs i ∧ i ∉ changed := by
  rw [process _ (i ≠ ·) (fun rows _ => disabled rows)]
  exact and_congr_right' ⟨fun h m => h i m rfl, fun h _ m eq => h (eq ▸ m)⟩

theorem written (xs : Rows) (changed : Option (List Nat)) :
    Ready p (applyWrites xs changed) i ↔ Ready p xs i ∧ changed.any (!·.contains i) := by
  cases changed with
  | none => simp [applyWrites,Ready]
  | some ds => simp [applyWrites,clearWritten,drop]

theorem forwarded (args : List Nat) :
    Ready p (forward name w xs args) i ↔ Ready p xs i ∧
      ∀ j, args[j]? = some i → p (name,j) ∧ w j = false := by
  change Ready p (args.zipIdx.foldl (pass name w) xs) i ↔ _
  rw [process _ (Send p i name w) (fun _ => passed)]
  apply and_congr_right_iff.mpr
  intro _
  refine ⟨fun h j m => h (i,j) (List.mk_mem_zipIdx_iff_getElem?.mpr m) rfl,?_⟩
  rintro h ⟨a,j⟩ m eq
  change a = i at eq
  cases eq
  exact h j (List.mk_mem_zipIdx_iff_getElem?.mp m)

theorem listed (xs : Rows) :
    (∃ vs, (i,vs) ∈ Analysis.Indexed.entries xs id ∧ ∀ k ∈ vs, p k) ↔ Ready p xs i := by
  simp only [Ready,Analysis.Indexed.mem_entries,id_eq,exists_eq_right]

end Rows
end Vive.Core.FormalPlan
