-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Declared
import Vive.Core.Check.Contract
import ViveProofs.CoreSyntax.Physical.Assembly.Admission

/-! The final checked worker preserves the assembly interface
    validated on its source declaration before body lowering. -/
namespace ViveProofs.CoreSyntax.Physical.Assembly
open Vive.Core (Proc check check_bodies)
open Vive.Core.Check (checkDecl declaration_local local_decl)
open Vive.Core.Admission (Origin contract declaredContract)

theorem admitted (ok : checkDecl p d mode = .ok ()) (leaf : d.nativeLeaf = some (.assembly vs)) :
    Admitted d p.records vs := by
  apply (admitted_iff leaf).mp
  unfold checkDecl at ok
  simp only [leaf,Bool.false_eq_true,if_true,if_false,pure_bind] at ok
  repeat' obtain ⟨_,header,ok⟩ := Vive.Core.Result.bind_ok ok
  exact header

theorem source_contract {o : Origin} (ok : o.Produces p mode excluded image) (entry : q ∈ image.procs)
    (selected : q.decl.nativeLeaf = some (.assembly vs)) :
    ∃ d ∈ o.source.procs, d.nativeLeaf = some (.assembly vs) ∧ Admitted d p.records vs ∧ contract q.decl = contract d := by
  obtain ⟨d,mem,eq⟩ := ok.contract entry
  have origin : q.decl.nativeLeaf = d.nativeLeaf := by
    unfold declaredContract at eq
    split at eq
    all_goals
      have same := congrArg Proc.nativeLeaf eq
      exact same
  have raw := origin.symm.trans selected
  simp only [declaredContract,raw,Option.isSome_some,Bool.true_or,if_true] at eq
  refine ⟨d,mem,raw,?_,eq⟩
  rw [←ok.records]
  exact admitted (local_decl (declaration_local ok.declarations mem)).1 raw

theorem produced {o : Origin} (ok : o.Produces p mode excluded image) (entry : q ∈ image.procs)
    (selected : q.decl.nativeLeaf = some (.assembly vs)) : Interface q.decl vs := by
  obtain ⟨d,_,_,valid,eq⟩ := source_contract ok entry selected
  change Interface (contract q.decl) vs
  rw [eq]
  exact valid.frame

theorem checked (ok : check p = .ok image) (entry : q ∈ image.procs)
    (selected : q.decl.nativeLeaf = some (.assembly vs)) : Interface q.decl vs :=
  let ⟨_,origin⟩ := check_bodies ok
  produced origin entry selected

/-- Each fresh result appears in a closed named operand of each
    target alternative, with the declared success/refusal occupancy. -/
theorem checked_output (ok : check p = .ok image) (entry : q ∈ image.procs) (selected : q.decl.nativeLeaf = some (.assembly vs))
    (target : v ∈ vs) (arg : s ∈ q.decl.args) (fresh : s.live = false) :
    q.decl.liveOnExit false s = false ∧ q.decl.liveOnExit true s = true ∧
      ∃ line ∈ v.instructions.toList, Written s.name line.toList :=
  (checked ok entry selected).output target arg fresh

end ViveProofs.CoreSyntax.Physical.Assembly
