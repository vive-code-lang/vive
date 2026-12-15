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

def Decision (g : Checked) (q : CheckedProc) (i : Nat) (via : Prop) : Prop :=
  match q.decl.nativeLeaf with
  | some (.linked w) => i ∈ w.readOnly
  | some _ => Foreign.retainedInput q.decl i
  | none => Direct g q i ∨ via

def Permitted (g : Checked) (q : CheckedProc) (i : Nat) := Decision g q i (Authorized g true (q.decl.name,i))

theorem preserves (g : Checked) (q : CheckedProc) (i : Nat) :
    ScalarInputs.preserves g q i ↔ Direct g q i ∨ checked g false (q.decl.name,i) := by
  let key := (q.decl.name,i)
  have eq : ScalarInputs.preserves g q i =
      ((ScalarInputs.specializations g q.decl.name).isEmpty && ScalarInputs.readOnly q i || checked g false key) := rfl
  rw [eq,Bool.or_eq_true]
  simp only [ScalarInputs.readOnly,Bool.and_eq_true,List.isEmpty_iff,←Array.all_toList,List.all_eq_true,Direct]
  rfl

private theorem grant_eq (g : Checked) (xs : List ScalarInputs.Formal) :
    ScalarInputs.validatesWith (.direct g) ScalarInputs.withGrant xs.contains = inspect g true xs := by
  funext k
  simp only [inspect,if_true,ScalarInputs.validates,ScalarInputs.validatesWith,ScalarInputs.withGrant,ScalarInputs.withGrants,Vive.Analysis.withMembers,Forwarding.direct]
  cases g.findProc? k.1 <;> rfl

theorem examined (g : Checked) (q : CheckedProc) (i : Nat) :
    ScalarInputs.acceptsReadOnly g q i ↔ Decision g q i (checked g true (q.decl.name,i)) := by
  unfold ScalarInputs.acceptsReadOnly ScalarInputs.acceptsWith ScalarInputs.withGrant ScalarInputs.withGrants Decision
  cases q.decl.nativeLeaf
  · simp only [Option.isSome_none,Bool.false_eq_true,if_false]
    change ScalarInputs.through (.direct g) q i (ScalarInputs.validatesWith (.direct g) ScalarInputs.withGrant) = true ↔ _
    simp only [ScalarInputs.through,ScalarInputs.Frontier.withPlan,grant_eq,Bool.or_eq_true,ScalarInputs.readOnly,Bool.and_eq_true,
      List.isEmpty_iff,←Array.all_toList,List.all_eq_true,Direct,checked]
    rfl
  · rename_i w
    cases w <;> first | exact List.contains_iff_mem | rfl

theorem permitted_of_valid {g : Checked} {q : CheckedProc} (well : WellFormed g (q.decl.name,i)) :
    ScalarInputs.acceptsReadOnly g q i ↔ Permitted g q i := by
  rw [examined,Permitted,checked_of_valid well]

theorem permitted {g : Checked} (simple : g.methods = []) (bounds : Bounded g) (opaque_ : Opaque g) :
    ScalarInputs.acceptsReadOnly g q i ↔ Permitted g q i := by
  rw [examined,Permitted,verified simple (fun _ => opaque_) (fun _ => bounds)]

end ViveProofs.Inputs.Scalar
