-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Alignment
import Vive.Core.Reference.Typing.Control

/-! A visited typing point has a partner in a validated alignment. When
    a caller follows a local refusal, the paired callee has visited a
    refusal return on both sides. This justifies exactly the edge that
    the alignment checks. -/
namespace Vive.Compiler.Correspondence.Alignment
open Core Reference

private theorem covered (cert : Certificate p q root) (reach : Typing.Reached p root notes a pc) :
    ∃ n ∈ cert.names, p.findProc? n = some a := by
  induction reach with
  | enter found => exact ⟨root,cert.rootMem,found⟩
  | next _ _ _ ih => exact ih
  | call _ fetch hit _ ih =>
    obtain ⟨n,inside,found⟩ := ih
    obtain ⟨_,_,left,_,pair⟩ := cert.lookup n inside
    cases Option.some.inj (left.symm.trans found)
    exact ⟨_,pair.calls fetch,hit⟩
  | callback _ fetch provider cb hit _ ih =>
    obtain ⟨n,inside,found⟩ := ih
    obtain ⟨_,_,left,_,pair⟩ := cert.lookup n inside
    cases Option.some.inj (left.symm.trans found)
    obtain ⟨_,_,left,_,pair⟩ := cert.lookup _ (pair.calls fetch)
    cases Option.some.inj (left.symm.trans provider)
    exact ⟨_,pair.header.2.2.2.1 _ cb,hit⟩

private theorem paired (cert : Certificate p q root) (path : Provider.LocalPath p a pc)
    (start : Site p q cert.names a b 0 0) : ∃ j, Site p q cert.names a b pc j := by
  induction path generalizing b with
  | entry => exact ⟨0,start⟩
  | jump _ fetch ih =>
    obtain ⟨i,here⟩ := ih start
    exact ⟨i,here.jump fetch⟩
  | op _ fetch ran ih =>
    obtain ⟨_,here⟩ := ih start
    obtain ⟨_,_,_,yes,no⟩ := here.step fetch
    split
    · exact ⟨_,yes⟩
    · exact ⟨_,no (refused ran (Bool.eq_false_iff.mpr (by assumption)))⟩
  | preflight _ fetch ih =>
    obtain ⟨_,here⟩ := ih start
    obtain ⟨_,_,_,_,no⟩ := here.step fetch
    exact ⟨_,no rfl⟩
  | foreign _ fetch found leaf ih =>
    obtain ⟨_,here⟩ := ih start
    obtain ⟨_,_,_,yes,no⟩ := here.step fetch
    split
    · exact ⟨_,yes⟩
    · exact ⟨_,no (foreign found leaf)⟩
  | returned _ fetch found local_ _ ret ih child =>
    obtain ⟨_,here⟩ := ih start
    obtain ⟨_,_,_,yes,no⟩ := here.step fetch
    split
    · exact ⟨_,yes⟩
    rename_i fail
    rw [Bool.eq_false_iff.mpr fail] at ret
    obtain ⟨x,y,lookup,right,pair⟩ := cert.lookup _ (here.calls fetch)
    cases Option.some.inj (lookup.symm.trans found)
    obtain ⟨k,last⟩ := child (pair.enter local_)
    have other := last.exit ret (.inr ⟨false,rfl⟩)
    exact ⟨_,no (canFail.refusal ⟨Array.mem_of_getElem? ret,Array.mem_of_getElem? other⟩ found right)⟩

theorem Certificate.visited (cert : Certificate p q root) (typed : Typing.WellTyped p root notes)
    (h : Typed.Visited p root notes a pc) :
    ∃ n ∈ cert.names, ∃ b j, p.findProc? n = some a ∧ q.findProc? n = some b ∧ Site p q cert.names a b pc j := by
  obtain ⟨n,inside,found⟩ := covered cert h.reached
  obtain ⟨_,_,left,right,pair⟩ := cert.lookup _ inside
  cases Option.some.inj (left.symm.trans found)
  have impl := (Typing.reachable_typed typed h.reached).2.1
  have leaf := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp impl).1
  obtain ⟨j,here⟩ := paired cert h.path (pair.enter leaf)
  exact ⟨n,inside,_,j,found,right,here⟩

end Vive.Compiler.Correspondence.Alignment
