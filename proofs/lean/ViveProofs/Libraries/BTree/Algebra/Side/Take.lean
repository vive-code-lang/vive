-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Side.Key

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Side

private def initial (v : Arena) (i : Nat) (s : Tape) :=
  ((Bank.empty.set 0 (Shared.loan v)).set 1 (own v i s)).set 2 (reg (count_ v i))

namespace Skip

def code (advance : String) : List Instr :=
  [.step (.set 5 (.lit 0)) 1 1,
   .step (.borrow 3 0 ⟨true,[0]⟩) 2 2,
   .step (.unpack 1 [4]) 3 3,
   .step (.call advance [] [5, 3, 4] []) 4 4,
   .step (.pack 1 [4]) 7 7,
   .step (.bin .sub 2 (.reg 2) (.lit 1)) 6 6,
   .ret true,
   .step (.endLoans [3]) 5 5]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 3 (Cursor.Advance.Layout p)
def inspect (p : Checked) (q : CheckedProc) := delegate p q 3 code 3 (Cursor.Advance.inspect p)

def args (v : Arena) (i : Nat) (s : Tape) := #[Shared.loan v,own v i s,reg (count_ v i)]

theorem worker (g : Layout p q) (h : Prepared v 0 s i) (lt : i < v.n) :
    ∃ cost t, Returns p pol cost (Machine.frame q (args v i s)) m true (args v (i+1) t) m ∧
      Prepared v 0 t (i+1) ∧ s.path.Same t.path := by
  obtain ⟨_,t,step,ok,same⟩ := Cursor.Advance.worker (pol:=pol) (m:=m) g.inner h
  rw [Read.moved lt] at step ok
  have proof : ∃ n, Returns p pol n (Machine.frame q (args v i s)) m true (args v (i+1) t) m := by
    apply Produces.returns
    refine Produces.start g.body (n:=6) (s:=initial v i s) ?_ rfl
    refine At.write (g.body.site 0) 5 0 rfl ?_
    refine At.borrow (g.body.site 1) v.object rfl ?_
    refine Records.unpack (g.body.site 2) [path v i s] rfl ?_
    let to_ := path v (i+1) t
    refine At.call g.target (g.body.site 3) (·.set 4 (some to_)) step rfl (restore_set rfl) ?_
    refine Records.pack (g.body.site 4) [to_] rfl ?_
    refine At.clear (g.body.site 7) 3 rfl ?_
    refine At.bin (g.body.site 5) (decrement lt) rfl ?_
    exact At.finish (g.body.site 6) (args v (i+1) t) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨_,ran⟩ := proof
  exact ⟨_,t,ran,ok,same⟩

end Skip

namespace Take

def code (peek skip : String) : List Instr :=
  [.step (.call peek [] [0, 1, 3] []) 1 4,
   .step (.call skip [] [0, 1, 2] []) 2 3,
   .ret true,
   .step (.drop 3) 4 4,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  get : Target p
  step : Target p
  body : Body q (code get.name step.name) 0
  peek : Key.Layout p get.proc
  skip : Skip.Layout p step.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let a ← target p q 0
  let b ← target p q 1
  return ⟨a,b,(← body? q (code a.name b.name) 0).down,← Key.inspect p a.proc,← Skip.inspect p b.proc⟩

def args (v : Arena) (i : Nat) (s : Tape) (x : Option Value) := #[Shared.loan v,own v i s,reg (count_ v i),x]

theorem worker (g : Layout p q) (h : Prepared v 0 s i) (lt : i < v.n) :
    ∃ cost t, Returns p pol cost (Machine.frame q (args v i s none)) m true
      (args v (i+1) t (ref (v.key i))) m ∧ Prepared v 0 t (i+1) ∧ s.path.Same t.path := by
  obtain ⟨_,ran⟩ := Key.peek (m:=m) (pol:=pol) g.peek h
  simp only [key,member,Read.forward lt,Option.map_some,Option.isSome_some] at ran
  obtain ⟨_,t,step,ok,same⟩ := Skip.worker (pol:=pol) (m:=m) g.skip h lt
  have proof : ∃ n, Returns p pol n (Machine.frame q (args v i s none)) m true (args v (i+1) t (ref (v.key i))) m := by
    apply Produces.returns
    refine Produces.start g.body (n:=4) (s:=initial v i s) ?_ rfl
    refine At.call g.get (g.body.site 0) (fun u => (u.set 1 (own v i s)).set 3 (ref (v.key i))) ran rfl (restore_pair rfl) ?_
    refine At.call g.step (g.body.site 1) (fun u => (u.set 1 (own v (i+1) t)).set 2 (reg (count_ v (i+1)))) step rfl
      (restore_pair rfl) ?_
    exact At.finish (g.body.site 2) (args v (i+1) t (ref (v.key i))) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨_,ran⟩ := proof
  exact ⟨_,t,ran,ok,same⟩

theorem spent (g : Layout p q) (h : Prepared v 0 s i) (stop : v.n ≤ i) :
    ∃ cost, Returns p pol cost (Machine.frame q (args v i s none)) m false (args v i s none) m := by
  obtain ⟨_,ran⟩ := Key.peek (m:=m) (pol:=pol) g.peek h
  have done_ : visit v 0 i = none := by simp [visit,Nat.not_lt.mpr stop]
  simp only [key,member,done_,Option.map_none,Option.isSome_none] at ran
  apply Produces.returns
  refine Produces.start g.body (n:=4) (s:=initial v i s) ?_ rfl
  refine At.call g.get (g.body.site 0) (fun u => (u.set 1 (own v i s)).set 3 none) ran rfl (restore_pair rfl) ?_
  exact At.finish (g.body.site 4) (args v i s none) rfl ⟨rfl,rfl,rfl⟩

end Take

end Side

end Algebra

end ViveProofs.Libraries.BTree
