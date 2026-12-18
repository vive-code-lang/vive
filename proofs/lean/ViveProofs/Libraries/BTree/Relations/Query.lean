-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Relations.Decide.Worker

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Relations

open Traversal

def args (t : Trees) (ans : Option Bool) := #[ref t.a.set,ref t.b.set,wordOf ans]

namespace Direct

def code (w : Bool) (target : String) : List Instr :=
  [.step (.set 4 (.lit (number w))) 1 1,
   .step (.call target [] [0,1,4,3] []) 2 4,
   .step (.scalar 2 (.integer ⟨.eq,IntDomain.word.rep,.word⟩ (.reg 3) (.lit 1))) 3 3,
   .ret true,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) (w : Bool) :=
  Delegate p q (code w) 2 (fun q => Decide.Layout p q key)

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) (w : Bool) : Option (Layout p q key w) :=
  delegate p q 1 (code w) 2 (fun q => Decide.inspect p q key)

theorem worker (t : Trees) (g : Layout p q t.a.projection w) :
    ∃ n ans mem, Returns p pol n (Machine.frame q (args t none)) m ans.isSome (args t ans) mem ∧ Decide.valid t w pol m ans mem := by
  obtain ⟨_,ans,mem,run_,receipt⟩ := Decide.worker (m:=m) (pol:=pol) t w g.inner
  have proof : ∃ n, Returns p pol n (Machine.frame q (args t none)) m ans.isSome (args t ans) mem := by
    apply Produces.returns
    refine Produces.start g.body (n:=5) (s:=(Bank.empty.set 0 (ref t.a.set)).set 1 (ref t.b.set)) ?_ rfl
    refine At.set (g.body.site 0) (number w) rfl ?_
    refine At.call g.target (g.body.site 1) (·.set 3 (wordOf ans)) run_ rfl (restore_set rfl) ?_
    cases ans with
    | none => exact At.finish (g.body.site 4) (args t none) rfl ⟨rfl,rfl,rfl⟩
    | some b =>
      have test : (IntOp.mk .eq IntDomain.word.rep .word).eval (number b) 1 = some (number b) := by
        dsimp [IntOp.eval]
        rw [IntDomain.decode_word,IntDomain.decode_word]
        cases b <;> rfl
      refine At.write (g.body.site 2) 2 (number b) ?_ ?_
      · rw [runOp,scalarResult,show readInteger _ (.reg 3) = .ok (number b) from rfl,
          show readInteger _ (.lit 1) = .ok 1 from rfl]
        simp only [bind,Except.bind,pure,Except.pure,test,Option.map]
        rfl
      exact At.finish (g.body.site 3) (args t (some b)) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨n,ran⟩ := proof
  exact ⟨n,ans,mem,ran,receipt⟩

end Direct

namespace Reverse

def code (subset : String) : List Instr :=
  [.step (.call subset [] [1, 0, 2] []) 1 2,
   .ret true,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) :=
  Delegate p q code 0 (fun q => Direct.Layout p q key true)
def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) :=
  delegate p q 0 code 0 (fun q => Direct.inspect p q key true)

theorem worker (t : Trees) (g : Layout p q t.a.projection) :
    ∃ n ans mem, Returns p pol n (Machine.frame q (args t none)) m ans.isSome (args t ans) mem ∧ Decide.valid t.flip true pol m ans mem := by
  have w : Direct.Layout p g.target.proc t.b.projection true := t.order ▸ g.inner
  obtain ⟨_,ans,mem,run_,receipt⟩ := Direct.worker (m:=m) (pol:=pol) t.flip w
  have proof : ∃ n, Returns p pol n (Machine.frame q (args t none)) m ans.isSome (args t ans) mem := by
    apply Produces.returns
    refine Produces.start g.body (n:=3) (s:=(Bank.empty.set 0 (ref t.a.set)).set 1 (ref t.b.set)) ?_ rfl
    refine At.call g.target (g.body.site 0) (·.set 2 (wordOf ans)) run_ rfl (restore_set rfl) ?_
    cases ans with
    | none => exact At.finish (g.body.site 2) (args t none) rfl ⟨rfl,rfl,rfl⟩
    | some b => exact At.finish (g.body.site 1) (args t (some b)) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨n,ran⟩ := proof
  exact ⟨n,ans,mem,ran,receipt⟩

end Reverse

inductive Test where | subset | disjoint | superset
  deriving DecidableEq

namespace Test

def name : Test → String
  | .subset => "btree_set_is_subset"
  | .disjoint => "btree_set_is_disjoint"
  | .superset => "btree_set_is_superset"

def Impl (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Test → Type
  | .subset => Direct.Layout p q key true
  | .disjoint => Direct.Layout p q key false
  | .superset => Reverse.Layout p q key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : (op : Test) → Option (op.Impl p q key)
  | .subset => Direct.inspect p q key true
  | .disjoint => Direct.inspect p q key false
  | .superset => Reverse.inspect p q key

def spec (op : Test) (t : Trees) (pol : RunPolicy) (m : Memory) (ans : Option Bool) (mem : Memory) :=
  Decide.valid (if op = .superset then t.flip else t) (op != .disjoint) pol m ans mem

/-- Actual selected reader under any policy. Refusal corresponds
    to a denied stack grant. The two sparse sets are preserved. -/
theorem correct (t : Trees) (op : Test) (g : op.Impl p q t.a.projection) :
    ∃ n ans mem, Returns p pol n (Machine.frame q (args t none)) m ans.isSome (args t ans) mem ∧ op.spec t pol m ans mem := by
  cases op
  · exact Direct.worker t g
  · exact Direct.worker t g
  · exact Reverse.worker t g

end Test

def methods : List Test := [.subset,.disjoint,.superset]

end Relations

end ViveProofs.Libraries.BTree
