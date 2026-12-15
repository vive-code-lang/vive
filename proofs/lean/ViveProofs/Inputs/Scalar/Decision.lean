-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Scalar.Provider

/-! Source-level decision for scalar arguments. Local checking may
    follow the written positions of each forwarded operand. Linked
    workers can supply their declared read-only positions directly. -/
namespace ViveProofs.Inputs.Scalar
open Vive.Core
open ScalarInputs (Forwarding)

def Direct (g : Checked) (q : CheckedProc) (i : Nat) :=
  ScalarInputs.specializations g q.decl.name = [] ∧ ScalarInputs.eligible q i ∧
    ∀ ins ∈ q.code.toList, ScalarInputs.keeps i ins

def Decision (g : Checked) (q : CheckedProc) (i : Nat) (via : Bool → Prop) : Prop :=
  match q.decl.nativeLeaf with
  | some (.linked w) => i ∈ w.readOnly
  | some _ => Foreign.retainedInput q.decl i
  | none => Direct g q i ∨ via false ∨ via true

def Permitted (g : Checked) (q : CheckedProc) (i : Nat) := Decision g q i (Authorized g · (q.decl.name,i))

private theorem unlinked (off : (Forwarding.direct g).linked.get = false) (q : CheckedProc) (m : q ∈ g.procs) :
    provider? q.decl = none := by
  change (g.procs.any (fun p => p.decl.nativeLeaf matches some (.linked _))) = false at off
  have no := List.any_eq_false.mp off q m
  unfold provider?
  split
  · rename_i w e
    simp [e] at no
  · rfl

private theorem sameness (off : (Forwarding.direct g).linked.get = false) (r) : checked g true r = checked g false r := by
  apply Bool.eq_iff_iff.mpr
  have both (xs) (j) : Observed g true xs j ↔ Observed g false xs j := by
    unfold Observed Check
    apply exists_congr
    intro q
    by_cases e : g.findProc? j.1 = some q
    · have m := List.mem_of_find?_eq_some (show g.procs.find? (fun x => x.decl.name == j.1) = some q by simpa using e)
      simp only [unlinked off q m]
    · simp only [e,false_and]
  simp only [checked_iff,both]

theorem preserves (g : Checked) (q : CheckedProc) (i : Nat) :
    ScalarInputs.preserves g q i ↔ Direct g q i ∨ checked g false (q.decl.name,i) := by
  let key := (q.decl.name,i)
  have eq : ScalarInputs.preserves g q i =
      ((ScalarInputs.specializations g q.decl.name).isEmpty && ScalarInputs.readOnly q i || checked g false key) := rfl
  rw [eq,Bool.or_eq_true]
  simp only [ScalarInputs.readOnly,Bool.and_eq_true,List.isEmpty_iff,←Array.all_toList,List.all_eq_true,Direct]
  rfl

theorem examined (g : Checked) (q : CheckedProc) (i : Nat) :
    ScalarInputs.acceptsReadOnly g q i ↔ Decision g q i (fun mode => checked g mode (q.decl.name,i)) := by
  let linked := (Forwarding.direct g).linked.get
  let r := (q.decl.name,i)
  unfold ScalarInputs.acceptsReadOnly ScalarInputs.acceptsWith Decision
  cases q.decl.nativeLeaf
  · change (if ScalarInputs.preserves g q i then true else if linked then checked g true r else false) = true ↔ _
    by_cases a : ScalarInputs.preserves g q i
    · rw [if_pos a]
      exact ⟨fun _ => ((preserves _ _ _).mp a).imp_right Or.inl,fun _ => rfl⟩
    · have ng := mt (preserves _ _ _).mpr a
      obtain ⟨no,missing⟩ := not_or.mp ng
      rw [if_neg a]
      cases h : linked
      · simp [sameness h (q.decl.name,i),no,missing]
      · simp [no,missing,r]
  · rename_i w
    cases w <;> first | exact List.contains_iff_mem | rfl

theorem permitted_of_valid {g : Checked} {q : CheckedProc} (well : WellFormed g (q.decl.name,i)) :
    ScalarInputs.acceptsReadOnly g q i ↔ Permitted g q i := by
  have eq : (fun m => checked g m (q.decl.name,i) = true) = (Authorized g · (q.decl.name,i)) := by
    funext mode
    exact propext (checked_of_valid well)
  rw [examined,eq]
  rfl

theorem permitted {g : Checked} (simple : g.methods = []) (bounds : Bounded g) (opaque_ : Opaque g) :
    ScalarInputs.acceptsReadOnly g q i ↔ Permitted g q i := by
  have eq : (fun m => checked g m (q.decl.name,i) = true) = (Authorized g · (q.decl.name,i)) := by
    funext mode
    exact propext (verified simple (fun _ => opaque_) (fun _ => bounds))
  rw [examined,eq]
  rfl

end ViveProofs.Inputs.Scalar
