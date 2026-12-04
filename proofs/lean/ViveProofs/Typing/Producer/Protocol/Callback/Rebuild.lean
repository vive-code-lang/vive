-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Protocol.Callback.Admission
import ViveProofs.Typing.Producer.Images

/-! The key library is read from lexical declarations, so cloned workers and synthesized helpers preserve callback ownership and explicit fault visibility. -/
namespace ViveProofs.Typing.Producer.Protocol

open Vive.Core

namespace Callback

open KeyLower Result Diagnostics.KeySources

private theorem blocks : Provider (Keys.fromBlocks name src xs ys outs parts_) := by intro _; rfl

private theorem derived (lib : Declared source.procs) (made : Derived source rs name rename req q) : Provider q := by
  cases made with
  | owned kind part t _ =>
    unfold Keys.owned
    dsimp only [Id.run,bind,pure,Id.instMonad]
    repeat' first | apply blocks | split
  | integer kind domain =>
    unfold Keys.integerTraversal
    dsimp only [Id.run,bind,pure,Id.instMonad]
    repeat' first | apply blocks | split
  | record kind sym ts found =>
    unfold Keys.recordTraversal
    dsimp only [Id.run,bind,pure,Id.instMonad]
    repeat' first | apply blocks | split
  | template _ _ h =>
    have ok := lib _ (List.mem_of_find?_eq_some h)
    exact ok

private theorem helpers (made : Keys.generate rs needs_ gen aux = .ok out) : Declared out := by
  rcases generated made with ⟨_,rfl⟩|⟨_,parse_,built⟩
  · simp [Declared]
  have lib := file parse_
  intro p mem
  rcases built.member mem with ⟨_,_,h⟩ | ⟨d,member,rfl⟩
  · exact derived lib h
  exact lib d member

private theorem cloned (src : Providers p) (read : clone p syms nm inst key gen = .ok dst) : Provider dst := by
  unfold clone at read
  obtain ⟨q,hit,read⟩ := bind_ok read
  have orig := src q (procedure_member hit)
  dsimp only at read
  split at read
  · rename_i native
    obtain ⟨_,_,read⟩ := bind_ok read
    cases read
    intro leaf
    change q.decl.nativeLeaf = none at leaf
    rw [leaf] at native
    contradiction
  simp only [pure_bind] at read
  split at read
  · cases read; exact orig
  obtain ⟨_,_,read⟩ := bind_ok read
  obtain ⟨⟨_,_,_⟩,_,read⟩ := bind_ok read
  cases read
  exact orig

theorem built (src : Providers p) (h : ConcreteImage.build p key all needs_ = .ok image) :
    Declared image.program.procs := by
  obtain ⟨workers,each,h⟩ := bind_ok h
  obtain ⟨generated_,emit,h⟩ := bind_ok h
  have lib := helpers emit
  cases h
  intro d mem
  rcases List.mem_append.mp mem with worker|helper_
  · obtain ⟨_,picked,rfl⟩ := List.mem_map.mp worker
    obtain ⟨⟨_,_⟩,_,made⟩ := mapM_produced each picked
    have lemma_ := cloned src made
    split <;> exact lemma_
  exact lib _ helper_

theorem excluded (src : Unsuppressed p) (h : ConcreteImage.build p key all needs_ = .ok image) : image.excludedFaults = {} := by
  have empty : p.procs.filter (·.excludesExplicitFault) = [] := by
    simpa only [List.filter_eq_nil_iff,Bool.not_eq_true] using src
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  cases h
  have absent (ys : List (ProcInstance × String)) : ys.filterMap (fun _ => (none : Option String)) = [] := by
    exact List.filterMap_eq_nil_iff.mpr (fun _ _=>rfl)
  simp [empty,absent]

theorem rechecked (src : Recorded p) (h : ConcreteImage.build p key all needs_ = .ok image)
    (recheck_ : image.recheck = .ok g) : Recorded g := by
  obtain ⟨_,made⟩ := image.recheck_bodies recheck_
  rw [excluded src.faults h] at made
  exact recorded made (built src.providers h)

private theorem unchanged (sh : Rescoped a q) (keep : Provider a.decl ∧ a.excludesExplicitFault = false) :
    Provider q.decl ∧ q.excludesExplicitFault = false := by induction sh <;> assumption

private theorem pruned (src : Recorded p) (cut : Pruned p g) : Recorded g := by
  have both q (m : q ∈ g.procs) : Provider q.decl ∧ q.excludesExplicitFault = false := by
    obtain ⟨_,h,sh⟩ := cut.worker m
    exact unchanged sh ⟨src.providers _ h,src.faults _ h⟩
  exact ⟨fun q m => (both q m).1,fun q m => (both q m).2⟩

theorem Recorded.selected (ok : Recorded p) (run : p.specializeRoots roots = .ok (g,labels)) : Recorded g := by
  rcases Images.stages run with empty | ⟨_,use_⟩ | ⟨_,_,_,_,_,build_,check_,cut⟩
  · constructor <;> simp [Providers,Unsuppressed,empty]
  · have same := (sourceGraph_workers use_).2.2
    exact ⟨fun q m=>ok.providers _ (same q m).1,fun q m=>ok.faults _ (same q m).1⟩
  exact pruned (rechecked ok build_ check_) cut

end Callback

end ViveProofs.Typing.Producer.Protocol
