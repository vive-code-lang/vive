-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Create.Grant

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Create

open Resident.Stable.Scratch (retire)
open Relations.Merge (test)

private def initialL (plan : Mode) := plan != .right
private def override_ : Mode → Bool
  | .done | .edge _ | .drain | .skip _ => true
  | _ => false
private def merged : Mode → Bool
  | .merge _ => true
  | _ => false

private theorem activate (g : Layout p q key) (pl : Mode) (ready : At p pol q 11 11 m (bank t k pl) P) :
    At p pol q 11 3 m (mode t k pl) P := by
  refine test (g.body.site 3) (merged pl) (by cases pl <;> (first | rfl | rename_i f;cases f <;> rfl)) ?_
  by_cases both : merged pl
  · simp only [both,↓reduceIte]
    refine At.write (g.body.site 4) 9 (number pl.leftOn) (by cases pl <;> first | rfl | contradiction) ?_
    refine At.write (g.body.site 5) 10 (number pl.rightOn) (by cases pl <;> first | rfl | contradiction) (At.jump (g.body.site 6) ?_)
    exact ready
  simp only [Bool.eq_false_iff.mpr both,Bool.false_eq_true,↓reduceIte]
  refine At.write (g.body.site 7) 10 (number pl.rightOn) (by cases pl <;> (first | rfl | contradiction | rename_i f;cases f <;> rfl)) ?_
  refine At.write (g.body.site 8) 9 (number (initialL pl)) (by cases pl <;> (first | rfl | contradiction | rename_i f;cases f <;> rfl)) ?_
  refine test (g.body.site 9) (override_ pl) (by cases pl <;> (first | rfl | contradiction | rename_i f;cases f <;> rfl)) ?_
  by_cases special : override_ pl
  · simp only [special,↓reduceIte]
    refine At.write (g.body.site 10) 9 (number pl.leftOn) (by cases pl <;> (first | rfl | contradiction | rename_i f;cases f <;> rfl)) ?_
    exact ready
  · simp only [Bool.eq_false_iff.mpr special,Bool.false_eq_true,↓reduceIte]
    have eq : initialL pl = pl.leftOn := by cases pl <;> first | rfl | contradiction
    rw [eq]
    exact ready

theorem worker (t : Trees) (k : Kind) (g : Layout p q t.a.projection) :
    ∃ n out mem, Returns p pol n (Machine.frame q (args t k none)) m out.isSome (args t k out) mem ∧ result t k pol m out mem := by
  obtain ⟨_,a⟩ := Into.Projection.Size.worker (pol:=pol) (m:=m) g.sizeJob t.a
  obtain ⟨_,b⟩ := Into.Projection.Size.worker (pol:=pol) (m:=m) g.sizeJob t.b
  obtain ⟨_,plan,c,h⟩ := Strategy.worker (m:=m) (pol:=pol) t g.planJob k
  have proof : Produces p pol (Machine.frame q (args t k none)) m (post t k pol m) := by
    refine Produces.start g.body (n:=11) (s:=base t k) ?_ rfl
    refine At.call g.size (g.body.site 0) (·.set 7 (reg t.a.n)) a rfl (by exact Nat.le_refl 2) (restore_set (by simp) rfl) ?_
    refine At.call g.size (g.body.site 1) (·.set 8 (reg t.b.n)) b rfl (by exact Nat.le_refl 2) (restore_set (by simp) rfl) ?_
    refine At.call g.plan (g.body.site 2) (·.put 6 plan.word) c rfl (by exact Nat.le_refl 4) (restore_set (by simp) rfl) ?_
    exact activate g plan (grants t k g plan h)
  obtain ⟨n,_,_,mem,ran,out,rfl,rfl,h⟩ := proof
  exact ⟨n,out,mem,ran,h⟩

namespace Public

def code (k : Kind) (new : String) : List Instr :=
  [.step (.set 3 (.lit k.number)) 1 1,.step (.call new [] [0,1,3,2] []) 2 3,.ret true,.ret false]

abbrev Layout (p : Checked) (q : CheckedProc) (k : Kind) (pr : StructuralKeys.Plan) :=
  Delegate p q (code k) 1 (fun q => Create.Layout p q pr)

def inspect (p : Checked) (q : CheckedProc) (k : Kind) (pr : StructuralKeys.Plan) : Option (Layout p q k pr) :=
  delegate p q 1 (code k) 1 (fun q => Create.inspect p q pr)

def args (t : Trees) (s : Option State) := #[Shared.loan t.a,Shared.loan t.b,s.map (State.value t)]

theorem worker (t : Trees) (k : Kind) (g : Layout p q k t.a.projection) :
    ∃ cost out mem, Returns p pol cost (Machine.frame q (args t none)) m out.isSome (args t out) mem ∧ result t k pol m out mem := by
  obtain ⟨_,out,mem,run_,resp⟩ := Create.worker (pol:=pol) (m:=m) t k g.inner
  have proof : ∃ n, Returns p pol n (Machine.frame q (args t none)) m out.isSome (args t out) mem := by
    apply StructuralKeys.Owned.returns
    refine Produces.start g.body (n:=4) (s:=(Bank.empty.set 0 (Shared.loan t.a)).set 1 (Shared.loan t.b)) ?_ rfl
    refine At.write (g.body.site 0) 3 k.number rfl ?_
    refine At.call g.target (g.body.site 1) (·.set 2 (out.map (State.value t))) run_ rfl (by exact Nat.le_refl 4) (restore_set (by simp) rfl) ?_
    cases out with
    | none => exact At.finish (g.body.site 3) (args t none) rfl ⟨rfl,rfl,rfl⟩
    | some c => exact At.finish (g.body.site 2) (args t (some c)) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨_,ran⟩ := proof
  exact ⟨_,out,mem,ran,resp⟩

end Public

end Create

end Algebra

end ViveProofs.Libraries.BTree
