-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Scalar.Decision
import ViveProofs.Packages.Retained.Execution

/-! The product's read-only positions are live scalar formals
    accepted by the language checker. A certified word in the
    retained input mask makes the forwarding test redundant. -/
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

private theorem word_input (d : Distinct g) (f : g.findProc? name = some q)
    (arg : q.decl.args[i]? = some s) (typed : s.ty = .word) (local_ : q.decl.nativeLeaf = none)
    (in_ : i ∈ (InputPlan.analyze g).getD name []) : Kind.word.allow g (q.decl.name,i) := by
  have ok := (Inputs.at_worker d f).mp in_
  simp only [Inputs.Contract,local_] at ok
  rcases ok with ⟨_,slot,_,_,t,ref⟩|word|desc
  · cases Option.some.inj (slot.symm.trans arg)
    rw [typed] at ref
    cases ref
  · exact word
  · rw [(d.find.mp f).2] at desc
    obtain ⟨s',same,_,_,ty,_⟩ := ((Kind.descriptor.accepted d f).mp desc).1
    cases Option.some.inj (same.symm.trans arg)
    simp [typed,Ty.isByteView] at ty

theorem certified (d : Distinct g) (read : g.findProc? name = some q)
    (s : q.decl.args[i]? = some slot) (word : slot.ty = .word) (local_ : q.decl.nativeLeaf = none)
    (plain : g.methods = []) (kept : i ∈ (InputPlan.analyze g).getD name []) :
    ScalarInputs.acceptsReadOnly g q i := by
  rw [Inputs.Scalar.examined,Inputs.Scalar.Decision,local_]
  exact .inr (.inl ((Inputs.Scalar.full plain).mpr (from_word d plain (word_input d read s word local_ kept))))

def Enabled (q : CheckedProc) (i : Nat) :=
  ∃ s, q.decl.args[i]? = some s ∧ s.live ∧ s.ty.isScalar

def checkedPositions (g : Checked) (q : CheckedProc) := q.decl.args.zipIdx.filterMap fun (s,i) =>
  if s.live && s.ty.isScalar && ScalarInputs.acceptsReadOnly g q i then some i else none

private theorem unchecked {g : Checked} {q : CheckedProc} {rs : List Nat} :
    scalarPermissions g q rs = q.decl.args.zipIdx.filterMap (fun (s,i) =>
      if s.live && s.ty.isScalar && ((s.ty == .word && g.methods.isEmpty && q.decl.nativeLeaf.isNone && rs.contains i) ||
          ScalarInputs.acceptsReadOnly g q i) then some i else none) := by
  simp only [scalarPermissions,Vive.Analysis.withMembers,ScalarInputs.Reader.withInputs]
  rw [Inputs.Scalar.indexed]
  cases g.methods.isEmpty <;> cases q.decl.nativeLeaf.isNone <;> simp

/-- Reusing certified word masks during ABI generation reproduces
    the exact list obtained by checking each scalar permission. -/
theorem shortcut (d : Distinct g) (read : g.findProc? n = some q) :
    scalarPermissions g q ((InputPlan.analyze g).getD n []) = checkedPositions g q := by
  rw [unchecked,checkedPositions]
  apply filterMap_agree
  rintro ⟨s,i⟩ m
  have a := List.mk_mem_zipIdx_iff_getElem?.mp m
  by_cases y : s.ty = .word ∧ g.methods = [] ∧ q.decl.nativeLeaf = none ∧ i ∈ (InputPlan.analyze g).getD n []
  · have ok := certified d read a y.1 y.2.2.1 y.2.1 y.2.2.2
    simp [ok]
  · simp [and_assoc,y]

theorem checked_iff : i ∈ checkedPositions g q ↔ Enabled q i ∧ ScalarInputs.acceptsReadOnly g q i := by
  simp [checkedPositions,Enabled,List.mem_filterMap,Prod.exists,List.mk_mem_zipIdx_iff_getElem?,←and_assoc,exists_and_right]

theorem readOnly_iff (d : Distinct g) (read : g.findProc? n = some q) :
    i ∈ scalarPermissions g q ((InputPlan.analyze g).getD n []) ↔ Enabled q i ∧ ScalarInputs.acceptsReadOnly g q i := by
  rw [shortcut d read,checked_iff]

end ViveProofs.Packages.Retained
