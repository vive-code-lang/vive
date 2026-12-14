-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.State
import ViveProofs.Libraries.BTree.Cursor.Clone

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Side

namespace Clone

def code (empty_ copy : String) : List Instr :=
  [.step (.set 9 (.lit 0)) 1 1,
   .step (.cmp .eq (.reg 2) (.lit 7)) 2 5,
   .step (.call empty_ [] [0, 9, 4] []) 3 13,
   .step (.move 4 3) 4 4,
   .ret true,
   .step (.borrow 5 0 ⟨true,[0]⟩) 6 6,
   .step (.unpack 1 [7]) 7 7,
   .step (.call copy [] [5, 7, 6] []) 8 12,
   .step (.pack 1 [7]) 9 9,
   .step (.pack 8 [6]) 14 14,
   .step (.move 8 3) 11 11,
   .ret true,
   .step (.pack 1 [7]) 15 15,
   .ret false,
   .step (.endLoans [5]) 10 10,
   .step (.endLoans [5]) 13 13]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  empty_ : Target p
  copy : Target p
  body : Body q (code empty_.name copy.name) 6
  empty_Job : Side.Open.Layout p empty_.proc key
  copyJob : Cursor.Clone.Layout p copy.proc

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let empty_ ← target p q 2
  let copy ← target p q 7
  let body ← body? q (code empty_.name copy.name) 6
  return ⟨empty_,copy,body.down,
    ← Side.Open.inspect p empty_.proc key,← Cursor.Clone.inspect p copy.proc⟩

theorem position {v : Arena} (h : i ≤ v.n) : Cursor.Clone.copyCut v 0 i = i := by
  by_cases ok : i<v.n
  · simp [Cursor.Clone.copyCut,visit,ok]
  · simp [Cursor.Clone.copyCut,visit,ok];omega

theorem dir (v : Arena) (i : Nat) : Cursor.Clone.copyDir v 0 i = 0 := by simp [Cursor.Clone.copyDir]

def pos (v : Arena) (a : Arm) (blank : Bool) := if blank then v.n else a.i
def need (v : Arena) (a : Arm) (blank : Bool) := if blank then 0 else Cursor.Clone.demand v 0 a.i a.tape

def args (v : Arena) (a : Arm) (mode : UInt64) (k : Bool) (out : Option Tape) :=
  #[Shared.loan v,some (a.value v),word mode,out.map (value v (pos v a k))]

def post (v : Arena) (a : Arm) (mode : UInt64) (k : Bool) (pol : RunPolicy) (m : Memory) : Post :=
  fun ok vals mem => ∃ out, ok = out.isSome ∧ vals = args v a mode k out ∧
    Acquired v 0 (pos v a k) pol (need v a k) m out mem

theorem worker {mode : UInt64} {a : Arm} (g : Layout p q pr) (done : mode = 7 ↔ k = true) (tree : Shape v z) (ok : a.Valid v) :
    ∃ n out mem, Returns p pol n (Machine.frame q (args v a mode k none)) m out.isSome (args v a mode k out) mem ∧
      Acquired v 0 (pos v a k) pol (need v a k) m out mem := by
  let s := ((Bank.empty.set 0 (Shared.loan v)).set 1 (some (a.value v))).put 2 mode
  have proof : Produces p pol (Machine.frame q (args v a mode k none)) m (post v a mode k pol m) := by
    refine Produces.start g.body (n:=10) (s:=s) ?_ rfl
    refine At.set (g.body.site 0) 0 rfl ?_
    refine At.eq (g.body.site 1) mode rfl ?_ ?_
    · intro yes
      have eq := done.mp yes
      subst k
      obtain ⟨_,d,mem,ran,got⟩ := Side.Open.worker (pol:=pol) (m:=m) g.empty_Job tree false
      refine At.call g.empty_ (g.body.site 2) (·.set 4 (d.map (value v v.n))) ran rfl (restore_set rfl) ?_
      cases d with
      | none =>
        exact At.finish (g.body.site 13) (args v a mode true none) rfl ⟨_,rfl,rfl,got⟩
      | some d =>
        refine Resident.Stable.move (g.body.site 3) (val:=value v v.n d) rfl ?_
        exact At.finish (g.body.site 4) (args v a mode true (some d)) rfl ⟨_,rfl,rfl,got⟩
    · intro no
      have eq : k = false := Bool.eq_false_iff.mpr (fun hit => no (done.mpr hit))
      subst k
      obtain ⟨_,d,mem,ran,got,_⟩ := Cursor.Clone.worker (pol:=pol) (m:=m) g.copyJob v 0 a.i a.tape ok.1
      simp only [Cursor.Clone.result,dir,position ok.1.bound] at ran got
      let cur := path v a.i a.tape
      refine At.borrow (g.body.site 5) v.object rfl ?_
      refine Records.unpack (g.body.site 6) [cur] rfl ?_
      refine At.call g.copy (g.body.site 7) (·.set 6 (d.map (path v a.i))) ran rfl (restore_set rfl) ?_
      cases d with
      | none =>
        refine Records.pack (g.body.site 12) [cur] rfl ?_
        refine At.clear (g.body.site 15) 5 rfl ?_
        exact At.finish (g.body.site 13) (args v a mode false none) rfl ⟨_,rfl,rfl,got⟩
      | some d =>
        refine Records.pack (g.body.site 8) [cur] rfl ?_
        refine Records.pack (g.body.site 9) [path v a.i d] rfl ?_
        refine At.clear (g.body.site 14) 5 rfl ?_
        refine Resident.Stable.move (g.body.site 10) (val:=value v a.i d) rfl ?_
        exact At.finish (g.body.site 11) (args v a mode false (some d)) rfl ⟨_,rfl,rfl,got⟩
  obtain ⟨n,_,_,mem,ran,d,rfl,rfl,got⟩ := proof
  exact ⟨n,d,mem,ran,got⟩

end Clone

end Side

end Algebra

end ViveProofs.Libraries.BTree
