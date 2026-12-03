-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Front
import ViveProofs.Renderer.Ordered.Assertions
import ViveProofs.Renderer.Ordered.Evaluation

/-! Every condition on either side of the trip-count operation is
    defined at its actual evaluation point. Failing a condition
    jumps directly to the original loop. -/
namespace ViveProofs.Renderer.Ordered
open Vive.C.Scalar Vive.C.Scalar.Ordered
open Renderer.Motion (get Full Same Ready cell)
open Vive.C.Scalar.Motion (sources Need)
variable {a : Address} {s : Store} {e : Expr} {n : Need} {v : UInt64} {p : Place}

theorem usable (test : Usable inputs e) (ok : Full a s inputs) : ∃ x, WordInput (get a s) e x := by
  obtain ⟨⟨term⟩,_⟩ := Option.isSome_iff_exists.mp test.1
  have available : Full a s (sources e) := fun p pos => ok p (test.2 pos)
  obtain ⟨x,got⟩ := Motion.total (ops := .specified) term available
  exact ⟨x,Motion.kind term available,got⟩

private theorem false_test (test : Testable inputs e) (ok : Full a s inputs) :
    ∃ flag, Test (get a s) (.unary .logicalNot e) flag := by
  unfold Testable at test
  split at test <;> try contradiction
  obtain ⟨cmp,x,y⟩ := test
  obtain ⟨_,_,hx⟩ := usable x ok
  obtain ⟨_,_,hy⟩ := usable y ok
  obtain ⟨b,hit⟩ := Motion.condition cmp hx hy
  exact ⟨b.val == 0,by unfold Test; rw [Expr.eval,hit]; rfl⟩

theorem guard_checks (tests : Tests inputs list) (ok : Full a s inputs) (back : String) :
    ∃ follow : Bool, (follow = true → Assertions inputs list a s) ∧ ∀ k, execute a (checks back list) k (State.enter [] s) =
      if follow then k (State.enter [] s) else some ⟨back,s⟩ := by
  induction list with
  | nil => exact ⟨true,by simp [Assertions],fun _ => rfl⟩
  | cons e xs ih =>
    obtain ⟨term,rest⟩ := List.forall_mem_cons.mp tests
    obtain ⟨flag,hit⟩ := false_test term ok
    have one (k) : execute a (checks back (e::xs)) k (State.enter [] s) =
        if flag then some ⟨back,s⟩ else execute a (checks back xs) k (State.enter [] s) :=
      branch_exec hit
    cases flag
    · obtain ⟨yes,traces,h⟩ := ih rest
      exact ⟨yes,fun q => accepted term ok hit (traces q),fun k => (one k).trans (h k)⟩
    · exact ⟨false,by simp,one⟩

theorem place (old : s (a p) = some (cell v)) : WordInput (get a s) (readWord p) v := by
  refine ⟨?_,Motion.load old⟩
  change (s (a p)).map Cell.ty = some .u64
  rw [old];rfl

theorem detached (h : ApartFrom a p xs) : Same a s (put s (a p) obj) xs := fun _ pos => if_neg (h _ pos)

theorem update (before : Ready keys n a s) (apart : ApartFrom a p n.cells) (v : UInt64) :
    Ready keys n a (put s (a p) (cell v)) :=
  ⟨Motion.allocate before.1 v,Motion.moved (detached apart) before.2⟩

theorem count_fits {start bound : UInt64} (hit : (ascent cmp stride).count? start.toNat bound.toNat = some total)
    (step : stride ≠ 0) : total < 2^64 := by
  have end_ := lap_in_word hit (Nat.le_refl total)
  change start.toNat + total * stride.toNat < 2^64 at end_
  have diff : stride.toNat ≠ 0 := fun eq => step (UInt64.toNat_inj.mp eq)
  have scale := Nat.mul_le_mul_left total (show 1 ≤ stride.toNat by omega)
  omega

end ViveProofs.Renderer.Ordered
