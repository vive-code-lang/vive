-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Peeling.Driver
import ViveProofs.Renderer.Profiles.Costs

/-! An execution of n hot C blocks corresponds to between n and 2n
    cold C blocks, with the same service state and active/suspended
    objects. Termination is equivalent under unbounded fuel. -/
namespace ViveProofs.Renderer.Peeling.Driver
open Vive.C.Scalar Vive.C.Scalar.Peeling
variable {hot cold : Config σ} (service : Handler σ) {xs ys : List String}

private theorem together (typed : Typed hot.1) (rel : Together hot cold) :
    Profiles.Driver.Together Coupled hot cold := ⟨⟨typed,rel.1⟩,rel.2⟩

theorem cost (units : Units xs ys) (typed : Typed hot.1) (rel : Together hot cold) (n : Nat) :
    ∃ k, n ≤ k ∧ k ≤ 2*n ∧ Together (run service xs n hot) (run service ys k cold) := by
  obtain ⟨k,lo,hi,⟨_,ok⟩,same⟩ := Profiles.Driver.cost service (system units) (together typed rel) n
  exact ⟨k,lo,hi,ok,same⟩

theorem returns_iff (units : Units xs ys) (typed : Typed hot.1) (rel : Together hot cold) :
    (∃ n, run service xs n hot = (.returned flag out,t)) ↔
      ∃ n, run service ys n cold = (.returned flag out,t) := by
  simpa only [id_eq,exists_eq_left] using
    Profiles.Driver.returns_iff (flag := flag) (dest := out) (t := t) service (system units) (together typed rel)

theorem defined (units : Units xs ys) (typed : Typed hot.1) (rel : Together hot cold)
    (ok : ∀ n, (run service ys n cold).1 ≠ .undefined) : (run service xs n hot).1 ≠ .undefined :=
  (Profiles.Driver.defined service (system units) (together typed rel)).mpr ok n

end ViveProofs.Renderer.Peeling.Driver
