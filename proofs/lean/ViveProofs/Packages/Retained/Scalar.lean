-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Scalar.Decision
import ViveProofs.Packages.Retained.Execution

/-! The product's read-only positions are live scalar formals
    accepted by the language checker. A certified scalar in the
    retained input mask can supply the read if all linked grants agree. -/
namespace ViveProofs.Packages.Retained
open Vive.Core Vive.Compiler.Package
open Inputs (Kind Distinct)
open Inputs.Scalar (Authorized)

private theorem from_word (names : Distinct g) (plain : g.methods = []) (ok : Kind.word.allow g key) :
    Authorized g false key := by
  intro j m
  have path := (Inputs.Scalar.Traversal.flow plain).mp m
  have accepted := path.allowed names ok
  obtain ⟨q,mem,name,⟨_,_,_,eligible⟩,all⟩ := Kind.word.allowed.mp accepted
  have w : Inputs.Scalar.Body q j.2 (Kind.word.allow g) := ⟨eligible,all⟩
  refine ⟨q,names.find.mpr ⟨mem,name⟩,?_⟩
  unfold Inputs.Scalar.Check
  cases Inputs.Scalar.provider? q.decl <;> exact w.replace (fun _ _ => trivial)

private theorem scalar_input (d : Distinct g) (f : g.findProc? name = some q)
    (arg : q.decl.args[i]? = some s) (typed : s.ty.isScalar) (local_ : q.decl.nativeLeaf = none)
    (in_ : i ∈ (InputPlan.analyze g).getD name []) : Kind.word.allow g (q.decl.name,i) := by
  have ok := (Inputs.at_worker d f).mp in_
  simp only [Inputs.Contract,local_] at ok
  rcases ok with ⟨_,slot,_,_,t,ref⟩|word|desc
  · cases Option.some.inj (slot.symm.trans arg)
    simp [ref,Ty.isScalar] at typed
  · exact word
  · rw [(d.find.mp f).2] at desc
    obtain ⟨s',same,_,_,ty,_⟩ := ((Kind.descriptor.accepted d f).mp desc).1
    cases Option.some.inj (same.symm.trans arg)
    unfold Ty.isScalar at typed
    split at typed <;> simp_all [Ty.isByteView]

private theorem granted (agreement : ScalarInputs.grantsRetained g) (checked : Inputs.Scalar.checked g false key) :
    Inputs.Scalar.checked g true key := by
  simp only [Inputs.Scalar.checked,Bool.and_eq_true,List.all_eq_true] at checked ⊢
  refine ⟨checked.1,fun k m => ?_⟩
  have body := checked.2 k m
  change ScalarInputs.validates g _ k = true at body
  unfold Inputs.Scalar.inspect
  simp only [if_true]
  split
  · rename_i w given
    obtain ⟨q,hit,leaf⟩ := Option.bind_eq_some.mp given
    simp only [ScalarInputs.validates,ScalarInputs.validatesWith,hit,Option.any_some,Bool.and_eq_true] at body
    have issued := List.all_eq_true.mp agreement _ (findDecl?_member hit).1
    simp [leaf,Vive.Analysis.withMembers,List.all_eq_true] at issued
    have eligible := body.1
    simp [ScalarInputs.eligible,leaf,Foreign.retainedInput,Foreign.inputSubset?] at eligible
    have has := issued _ eligible.1
    cases arg : q.decl.args[k.2]? <;> simp_all
  · exact body

theorem certified (agreement : ScalarInputs.grantsRetained g) (d : Distinct g) (read : g.findProc? name = some q)
    (s : q.decl.args[i]? = some slot) (scalar : slot.ty.isScalar) (local_ : q.decl.nativeLeaf = none)
    (plain : g.methods = []) (kept : i ∈ (InputPlan.analyze g).getD name []) :
    ScalarInputs.acceptsReadOnly g q i := by
  rw [Inputs.Scalar.examined,Inputs.Scalar.Decision,local_]
  exact .inr (granted agreement ((Inputs.Scalar.full plain).mpr (from_word d plain (scalar_input d read s scalar local_ kept))))

def Enabled (q : CheckedProc) (i : Nat) :=
  ∃ s, q.decl.args[i]? = some s ∧ s.live ∧ s.ty.isScalar

def checkedPositions (g : Checked) (q : CheckedProc) := q.decl.args.zipIdx.filterMap fun (s,i) =>
  if s.live && s.ty.isScalar && ScalarInputs.acceptsReadOnly g q i then some i else none

private theorem unchecked {g : Checked} {q : CheckedProc} {rs : List Nat} :
    scalarPermissions g q rs = q.decl.args.zipIdx.filterMap (fun (s,i) =>
      if s.live && s.ty.isScalar && ((g.methods.isEmpty && q.decl.nativeLeaf.isNone && rs.contains i && ScalarInputs.grantsRetained g) ||
          ScalarInputs.acceptsReadOnly g q i) then some i else none) := by
  have grants : ({} : ScalarInputs.Reader g).context.val.grants.get = ScalarInputs.grantsRetained g := rfl
  simp only [scalarPermissions,Vive.Analysis.withMembers,ScalarInputs.Reader.withInputs,grants]
  rw [Inputs.Scalar.indexed]
  cases g.methods.isEmpty <;> cases q.decl.nativeLeaf.isNone <;> simp

/-- Reusing certified scalar masks during ABI generation reproduces
    the exact list obtained by checking each scalar permission. -/
theorem shortcut (d : Distinct g) (read : g.findProc? n = some q) :
    scalarPermissions g q ((InputPlan.analyze g).getD n []) = checkedPositions g q := by
  rw [unchecked,checkedPositions]
  apply filterMap_agree
  rintro ⟨s,i⟩ m
  have a := List.mk_mem_zipIdx_iff_getElem?.mp m
  by_cases y : g.methods = [] ∧ q.decl.nativeLeaf = none ∧ i ∈ (InputPlan.analyze g).getD n [] ∧ ScalarInputs.grantsRetained g
  · by_cases typed : s.ty.isScalar
    · have ok := certified y.2.2.2 d read a typed y.2.1 y.1 y.2.2.1
      simp [ok]
    · simp [typed]
  · simp [and_assoc,y]

theorem checked_iff : i ∈ checkedPositions g q ↔ Enabled q i ∧ ScalarInputs.acceptsReadOnly g q i := by
  simp [checkedPositions,Enabled,List.mem_filterMap,Prod.exists,List.mk_mem_zipIdx_iff_getElem?,←and_assoc,exists_and_right]

theorem readOnly_iff (d : Distinct g) (read : g.findProc? n = some q) :
    i ∈ scalarPermissions g q ((InputPlan.analyze g).getD n []) ↔ Enabled q i ∧ ScalarInputs.acceptsReadOnly g q i := by
  rw [shortcut d read,checked_iff]

end ViveProofs.Packages.Retained
