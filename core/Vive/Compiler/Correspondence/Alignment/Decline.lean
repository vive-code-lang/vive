-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Alignment.Graph
import Vive.Core.SSA.Assembly

/-! Replacing aligned assembly leaves by the reference refusal body
    preserves the caller's two edges. The two replacement bodies start
    at the same refusal return. -/
namespace Vive.Compiler.Correspondence.Alignment
open Core Analysis.Reachable

private theorem Body.assembly (pair : Body p q names a b) : a.decl.isAssembly = b.decl.isAssembly := by
  unfold Proc.isAssembly
  rw [pair.header.2.1]

private theorem flags {pc : Nat} (c : Certificate p q root) (pair : Body p q c.names a b)
    (fetch : a.code[pc]? = some (.step op y z)) :
    refusal p q op = refusal p.declineAssembly q.declineAssembly op := by
  cases op <;> try rfl
  rename_i n ts xs ws
  cases ws <;> try rfl
  obtain ⟨x,y,left,right,same⟩ := c.lookup n (pair.calls fetch)
  simp only [refusal,Checked.declined_find,left,right,Option.map,Option.all]
  by_cases h : x.decl.isAssembly
  · obtain ⟨hx,cx⟩ := CheckedProc.assembly_declined h
    obtain ⟨hy,cy⟩ := CheckedProc.assembly_declined (same.assembly ▸ h)
    have leaf : x.decl.nativeLeaf.isSome := by
      unfold Proc.isAssembly at h
      split at h <;> first | contradiction | rename_i _ spec; simp [spec]
    simp [hx,cx,hy,cy,leaf]
  · rw [CheckedProc.assembly_kept h,CheckedProc.assembly_kept (same.assembly ▸ h)]

private theorem returns {a b : CheckedProc} (left : a.code = #[.ret false]) (right : b.code = #[.ret false]) :
    edges p q a b (0,0) = .ok [] := by
  simp [edges,head,skip,left,right,pure,Except.pure,bind,Except.bind]

private theorem terminal (done : edges p q a b (0,0) = .ok []) (reach : Reach [(0,0)] (edges p q a b) xy) :
    xy = (0,0) := by
  induction reach with
  | root member => simpa using member
  | step _ read mem ih => rw [ih,done] at read; cases read; contradiction

theorem Body.decline (c : Certificate p q root) (pair : Body p q c.names a b) :
    Body p.declineAssembly q.declineAssembly c.names a.declineAssembly b.declineAssembly := by
  by_cases h : a.decl.isAssembly
  · obtain ⟨l,left⟩ := CheckedProc.assembly_declined h
    obtain ⟨r,right⟩ := CheckedProc.assembly_declined (pair.assembly ▸ h)
    constructor
    · simp only [Header,l,r,left]
      exact ⟨pair.header.1,trivial,pair.header.2.2.1,pair.header.2.2.2.1,by simp [Link.Closed,Link.target]⟩
    · intro _ i j reach
      have done := returns (p := p.declineAssembly) (q := q.declineAssembly) left right
      exact ⟨[],by rw [terminal done reach]; exact done⟩
  · rw [CheckedProc.assembly_kept h,CheckedProc.assembly_kept (pair.assembly ▸ h)]
    have same : edges p q a b = edges p.declineAssembly q.declineAssembly a b :=
      funext fun _ => edges_congr (fun _ _ _ fetch => flags c pair fetch)
    refine ⟨pair.header,?_⟩
    simp only [Point,← same]
    exact pair.visit

def Certificate.decline (c : Certificate p q root) : Certificate p.declineAssembly q.declineAssembly root where
  names := c.names
  rootMem := c.rootMem
  lookup n mem := by
    obtain ⟨x,y,left,right,pair⟩ := c.lookup n mem
    exact ⟨_,_,by rw [Checked.declined_find,left]; rfl,by rw [Checked.declined_find,right]; rfl,pair.decline c⟩

end Vive.Compiler.Correspondence.Alignment
