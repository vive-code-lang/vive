-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Relations.Boundary.Model

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Relations

open Traversal

namespace Boundary

def code (edge : String) : List Instr :=
  [.step (.set 5 (.lit 0)) 1 1,
   .step (.set 6 (.lit 1)) 2 2,
   .step (.cmp .eq (.reg 2) (.lit 1)) 3 8,
   .step (.call edge [] [0, 5, 1, 5, 4] []) 4 21,
   .step (.cmp .eq (.reg 4) (.lit 0)) 17 5,
   .step (.drop 4) 6 6,
   .step (.call edge [] [0, 6, 1, 6, 4] []) 7 21,
   .step (.cmp .eq (.reg 4) (.lit 2)) 17 19,
   .step (.call edge [] [0, 6, 1, 5, 4] []) 9 21,
   .step (.cmp .eq (.reg 4) (.lit 0)) 15 10,
   .step (.cmp .eq (.reg 4) (.lit 1)) 17 11,
   .step (.drop 4) 12 12,
   .step (.call edge [] [1, 6, 0, 5, 4] []) 13 21,
   .step (.cmp .eq (.reg 4) (.lit 0)) 15 14,
   .step (.cmp .eq (.reg 4) (.lit 1)) 17 19,
   .step (.set 3 (.lit 1)) 16 16,
   .ret true,
   .step (.set 3 (.lit 0)) 18 18,
   .ret true,
   .step (.set 3 (.lit 2)) 20 20,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  edge : Target p
  body : Body q (code edge.name) 3
  edgeJob : Extrema.Layout p edge.proc key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let edge ← target p q 3
  let body ← body? q (code edge.name) 3
  return ⟨edge,body.down,
    ← Extrema.inspect p edge.proc key⟩

def args (t : Trees) (w : Bool) (out : Option Value) := #[ref t.a.object,ref t.b.object,word (number w),out]
def post (t : Trees) (w : Bool) (m : Memory) : Post :=
  fun ok vals after_ => ∃ k, ok = true ∧ vals = args t w (word (encode k)) ∧ m = after_ ∧ cut t w k

private def writes : Option Bool → Nat
  | none => 19
  | some false => 17
  | some true => 15

private theorem settle (g : Layout p q key) (k : Option Bool) (cond : cut t w k)
    (out : Prefix (args t w (word (encode k))) (packed 7 (Bank.put s 3 (encode k)))) :
    At p pol q 7 (writes k) m s (post t w m) := by
  cases k with
  | none =>
    refine At.write (g.body.site 19) 3 2 rfl ?_
    exact At.finish (g.body.site 20) _ out ⟨_,rfl,rfl,rfl,cond⟩
  | some o =>
    cases o
    · refine At.write (g.body.site 17) 3 0 rfl ?_
      exact At.finish (g.body.site 18) _ out ⟨_,rfl,rfl,rfl,cond⟩
    · refine At.write (g.body.site 15) 3 1 rfl ?_
      exact At.finish (g.body.site 16) _ out ⟨_,rfl,rfl,rfl,cond⟩

private theorem forget (site : q.code[pc]? = some (.step (.drop i) y z)) (val : UInt64)
    (read : liveAt (packed n u) i = .ok (.word val))
    (next_ : At p pol q n y m (Bank.set u i none) P) : At p pol q n pc m u P := by
  refine At.advance site (ok:=true) ?_ next_
  simp [runOp,read,release,bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]

def bank (t : Trees) (w : Bool) := ((Bank.empty.set 0 (ref t.a.object)).set 1 (ref t.b.object)).put 2 (number w)
def start (t : Trees) (w : Bool) := ((bank t w).put 5 0).put 6 1

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  (t : Trees) (g : Layout p q t.a.projection) (ha : 0 < t.a.n) (hb : 0 < t.b.n)
include g ha hb

private theorem subset : At p pol q 7 3 m (start t true) (post t true m) := by
  obtain ⟨_,lo,first_,a⟩ := Extrema.worker (pol:=pol) (m:=m) t g.edgeJob ha hb false false
  obtain ⟨_,hi,second,b⟩ := Extrema.worker (pol:=pol) (m:=m) t g.edgeJob ha hb true true
  refine At.call g.edge (g.body.site 3) (·.put 4 lo) first_ rfl (by exact Nat.le_refl 5) (restore_set (by simp) rfl) ?_
  refine At.eq (g.body.site 4) lo rfl ?_ ?_
  · intro yes
    exact settle g (some false) ⟨lo,hi,a,b,by simp [verdict,yes]⟩ rfl
  intro no
  refine forget (g.body.site 5) lo rfl ?_
  refine At.call g.edge (g.body.site 6) (·.put 4 hi) second rfl (by exact Nat.le_refl 5) (restore_set (by simp) rfl) ?_
  refine At.eq (g.body.site 7) hi rfl ?_ ?_
  · intro yes
    exact settle g (some false) ⟨lo,hi,a,b,by simp [verdict,no,yes]⟩ rfl
  intro empty_
  exact settle g none ⟨lo,hi,a,b,by simp [verdict,no,empty_]⟩ rfl

private theorem disjoint : At p pol q 7 8 m (start t false) (post t false m) := by
  have right : Extrema.Layout p g.edge.proc t.b.projection := t.order ▸ g.edgeJob
  obtain ⟨_,lo,first_,a⟩ := Extrema.worker (pol:=pol) (m:=m) t g.edgeJob ha hb true false
  obtain ⟨_,hi,second,b⟩ := Extrema.worker (pol:=pol) (m:=m) t.flip right hb ha true false
  refine At.call g.edge (g.body.site 8) (·.put 4 lo) first_ rfl (by exact Nat.le_refl 5) (restore_set (by simp) rfl) ?_
  refine At.eq (g.body.site 9) lo rfl ?_ ?_
  · intro lt
    exact settle g (some true) ⟨lo,hi,a,b,by simp [verdict,lt]⟩ rfl
  intro ge
  refine At.eq (g.body.site 10) lo rfl ?_ ?_
  · intro eq
    exact settle g (some false) ⟨lo,hi,a,b,by simp [verdict,eq]⟩ rfl
  intro ne
  refine forget (g.body.site 11) lo rfl ?_
  refine At.call g.edge (g.body.site 12) (·.put 4 hi) second rfl (by exact Nat.le_refl 5) (restore_set (by simp) rfl) ?_
  refine At.eq (g.body.site 13) hi rfl ?_ ?_
  · intro lt
    exact settle g (some true) ⟨lo,hi,a,b,by simp [verdict,ge,ne,lt]⟩ rfl
  intro ge'
  refine At.eq (g.body.site 14) hi rfl ?_ ?_
  · intro eq
    exact settle g (some false) ⟨lo,hi,a,b,by simp [verdict,ge,ne,eq]⟩ rfl
  intro ne'
  exact settle g none ⟨lo,hi,a,b,by simp [verdict,ge,ne,ge',ne']⟩ rfl

theorem worker (w : Bool) :
    ∃ n k, Returns p pol n (Machine.frame q (args t w none)) m true (args t w (word (encode k))) m ∧ cut t w k := by
  have proof : Produces p pol (Machine.frame q (args t w none)) m (post t w m) := by
    refine Produces.start g.body (n:=7) (s:=bank t w) ?_ rfl
    refine At.write (g.body.site 0) 5 0 rfl ?_
    refine At.write (g.body.site 1) 6 1 rfl ?_
    refine At.advance (g.body.site 2) (ok:=w) (t:=start t w) (after:=m) (by cases w <;> rfl) ?_
    cases w
    · exact disjoint t g ha hb
    · exact subset t g ha hb
  obtain ⟨n,_,_,_,ran,k,rfl,rfl,rfl,claim⟩ := proof
  exact ⟨n,k,ran,claim⟩

end Boundary

end Relations

end ViveProofs.Libraries.BTree
