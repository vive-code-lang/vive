-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Front
import ViveProofs.Renderer.Motion.Known

/-! A successful preheader may establish an equality invariant.
    Its operand is one of the live words, so it survives the
    following write to the private trip-count object. -/
namespace ViveProofs.Renderer.Ordered
open Vive.C.Scalar Vive.C.Scalar.Ordered
open Vive.C.Scalar.Motion (Fixed)
open Renderer.Motion (Same Full Stored get)
variable {a : Address} {s t : Store} {x : Fixed}

private theorem negated (val : s (a x.key) = some (Motion.cell v)) :
    Test (get a s) (.unary .logicalNot x.test) (v != x.word) := by
  have cmp : Test (get a s) x.test (v == x.word) := Words.cmp .eq (Motion.load val) (Motion.constant _)
  unfold Test at cmp ⊢
  rw [Expr.eval,cmp]
  change _ = some (truth (!(v == x.word)))
  cases v == x.word <;> rfl

theorem asserted (form : Testable inputs e) (args : Full a s inputs)
    (pass : Test (get a s) (.unary .logicalNot e) false) (eqn : Fixed.claim e = some m)
    (same : Same a s t inputs) : Stored a t m := by
  obtain ⟨⟨f,rfl⟩,_,rfl⟩ := Option.map_eq_some'.mp eqn
  have source : f.key ∈ inputs := form.2.1.2 (List.mem_cons_self)
  obtain ⟨v,hv⟩ := args _ source
  have cmp := negated hv
  have equal : v = f.word := by
    by_cases yes : v = f.word
    · exact yes
    have h : (v != f.word) = true := by simp [yes]
    rw [h] at cmp
    change _ = some (truth true) at cmp
    change _ = some (truth false) at pass
    rw [cmp] at pass
    cases pass
  exact (Motion.fixed_cell _).mpr (by rw [same _ source,hv,equal])

abbrev Assertions inputs (xs : List Expr) (a : Address) (s : Store) :=
  ∀ {t}, Same a s t inputs → ∀ m ∈ xs.filterMap Fixed.claim, Stored a t m

theorem accepted (form : Testable inputs e) (args : Full a s inputs)
    (pass : Test (get a s) (.unary .logicalNot e) false) (other : Assertions inputs rest a s) :
    Assertions inputs (e::rest) a s := by
  intro t same m mem
  obtain ⟨term,h,eq⟩ := List.mem_filterMap.mp mem
  rcases List.mem_cons.mp h with rfl | more
  · exact asserted form args pass eq same
  · exact other same m (List.mem_filterMap.mpr ⟨term,more,eq⟩)

theorem assume_ (live : Motion.Ready keys n a t) (same : Same a s t n.cells) (holds : Assertions n.inputs xs a s) :
    Motion.Ready keys (n.assume xs) a t := by
  refine ⟨live.1,live.2.inputs,?_⟩
  exact List.forall_mem_append.mpr ⟨live.2.saved,holds (List.forall_mem_append.mp same).1⟩

end ViveProofs.Renderer.Ordered
