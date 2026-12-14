-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Relations.Boundary.Model

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Relations

open Traversal

namespace Boundary

def code (edge : String) : List Instr :=
  [.step (.set 10 (.lit 0)) 1 1,
   .step (.set 11 (.lit 1)) 2 2,
   .step (.cmp .eq (.reg 2) (.lit 1)) 3 12,
   .step (.call edge [] [0, 10, 1, 10, 4] []) 4 24,
   .step (.cmp .eq (.reg 4) (.lit 0)) 5 7,
   .step (.set 3 (.lit 0)) 6 6,
   .ret true,
   .step (.call edge [] [0, 11, 1, 11, 5] []) 8 24,
   .step (.cmp .eq (.reg 5) (.lit 2)) 9 11,
   .step (.set 3 (.lit 0)) 10 10,
   .ret true,
   .jump 22,
   .step (.call edge [] [0, 11, 1, 10, 6] []) 13 24,
   .step (.cmp .eq (.reg 6) (.lit 2)) 17 14,
   .step (.select .eq 7 (.reg 6) (.lit 0) (.lit 1) (.lit 0)) 15 15,
   .step (.set 3 (.reg 7)) 16 16,
   .ret true,
   .step (.call edge [] [1, 11, 0, 10, 8] []) 18 24,
   .step (.cmp .eq (.reg 8) (.lit 2)) 22 19,
   .step (.select .eq 9 (.reg 8) (.lit 0) (.lit 1) (.lit 0)) 20 20,
   .step (.set 3 (.reg 9)) 21 21,
   .ret true,
   .step (.set 3 (.lit 2)) 23 23,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  edge : Target p
  body : Body q (code edge.name) 8
  edgeJob : Extrema.Layout p edge.proc key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let edge ← target p q 3
  let body ← body? q (code edge.name) 8
  return ⟨edge,body.down,
    ← Extrema.inspect p edge.proc key⟩

def args (t : Trees) (w : Bool) (out : Option Value) := #[ref t.a.object,ref t.b.object,word (number w),out]
def post (t : Trees) (w : Bool) (m : Memory) : Post :=
  fun ok vals after_ => ∃ k, ok = true ∧ vals = args t w (word (encode k)) ∧ m = after_ ∧ cut t w k

private theorem finish (site : q.code[pc]? = some (.ret true)) (k : Option Bool) (cond : cut t w k)
    (out : Prefix (args t w (word (encode k))) (packed 12 s)) : At p pol q 12 pc m s (post t w m) :=
  At.finish site _ out ⟨k,rfl,rfl,rfl,cond⟩

def bank (t : Trees) (w : Bool) := ((Bank.empty.set 0 (ref t.a.object)).set 1 (ref t.b.object)).put 2 (number w)
def start (t : Trees) (w : Bool) := ((bank t w).put 10 0).put 11 1

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  (t : Trees) (g : Layout p q t.a.projection) (ha : 0 < t.a.n) (hb : 0 < t.b.n)
include g ha hb

private theorem subset : At p pol q 12 3 m (start t true) (post t true m) := by
  obtain ⟨_,lo,first_,a⟩ := Extrema.worker (pol:=pol) (m:=m) t g.edgeJob ha hb false false
  obtain ⟨_,hi,second,b⟩ := Extrema.worker (pol:=pol) (m:=m) t g.edgeJob ha hb true true
  refine At.call g.edge (g.body.site 3) (·.put 4 lo) first_ rfl (restore_set rfl) ?_
  refine At.eq (g.body.site 4) lo rfl ?_ ?_
  · intro earlier
    refine At.set (g.body.site 5) 0 rfl ?_
    exact finish (g.body.site 6) (some false) ⟨lo,hi,a,b,by simp [verdict,earlier]⟩ rfl
  intro notEarlier
  refine At.call g.edge (g.body.site 7) (·.put 5 hi) second rfl (restore_set rfl) ?_
  refine At.eq (g.body.site 8) hi rfl ?_ ?_
  · intro later
    refine At.set (g.body.site 9) 0 rfl ?_
    exact finish (g.body.site 10) (some false) ⟨lo,hi,a,b,by simp [verdict,notEarlier,later]⟩ rfl
  intro notLater
  refine At.jump (g.body.site 11) ?_
  refine At.set (g.body.site 22) 2 rfl ?_
  exact finish (g.body.site 23) none ⟨lo,hi,a,b,by simp [verdict,notEarlier,notLater]⟩ rfl

private theorem disjoint : At p pol q 12 12 m (start t false) (post t false m) := by
  have right : Extrema.Layout p g.edge.proc t.b.projection := t.order ▸ g.edgeJob
  obtain ⟨_,lo,first_,a⟩ := Extrema.worker (pol:=pol) (m:=m) t g.edgeJob ha hb true false
  obtain ⟨_,hi,second,b⟩ := Extrema.worker (pol:=pol) (m:=m) t.flip right hb ha true false
  refine At.call g.edge (g.body.site 12) (·.put 6 lo) first_ rfl (restore_set rfl) ?_
  refine At.eq (g.body.site 13) lo rfl ?_ ?_
  · intro later
    refine At.call g.edge (g.body.site 17) (·.put 8 hi) second rfl (restore_set rfl) ?_
    refine At.eq (g.body.site 18) hi rfl ?_ ?_
    · intro later'
      refine At.set (g.body.site 22) 2 rfl ?_
      exact finish (g.body.site 23) none ⟨lo,hi,a,b,by simp [verdict,later,later']⟩ rfl
    intro notLater
    refine At.selectEq (g.body.site 19) hi 1 0 rfl rfl rfl ?_ ?_
    · intro earlier
      refine At.set (g.body.site 20) 1 rfl ?_
      exact finish (g.body.site 21) (some true) ⟨lo,hi,a,b,by simp [verdict,later,earlier]⟩ rfl
    intro notEarlier
    have tied := (b.values.resolve_left notEarlier).resolve_right notLater
    refine At.set (g.body.site 20) 0 rfl ?_
    exact finish (g.body.site 21) (some false) ⟨lo,hi,a,b,by simp [verdict,later,tied]⟩ rfl
  intro notLater
  refine At.selectEq (g.body.site 14) lo 1 0 rfl rfl rfl ?_ ?_
  · intro earlier
    refine At.set (g.body.site 15) 1 rfl ?_
    exact finish (g.body.site 16) (some true) ⟨lo,hi,a,b,by simp [verdict,earlier]⟩ rfl
  intro notEarlier
  have tied := (a.values.resolve_left notEarlier).resolve_right notLater
  refine At.set (g.body.site 15) 0 rfl ?_
  exact finish (g.body.site 16) (some false) ⟨lo,hi,a,b,by simp [verdict,tied]⟩ rfl

theorem worker (w : Bool) :
    ∃ n k, Returns p pol n (Machine.frame q (args t w none)) m true (args t w (word (encode k))) m ∧ cut t w k := by
  have proof : Produces p pol (Machine.frame q (args t w none)) m (post t w m) := by
    refine Produces.start g.body (n:=12) (s:=bank t w) ?_ rfl
    refine At.set (g.body.site 0) 0 rfl ?_
    refine At.set (g.body.site 1) 1 rfl ?_
    refine At.advance (g.body.site 2) (ok:=w) (t:=start t w) (after:=m) (by cases w <;> rfl) ?_
    cases w
    · exact disjoint t g ha hb
    · exact subset t g ha hb
  obtain ⟨n,_,_,_,ran,k,rfl,rfl,rfl,claim⟩ := proof
  exact ⟨n,k,ran,claim⟩

end Boundary

end Relations

end ViveProofs.Libraries.BTree
