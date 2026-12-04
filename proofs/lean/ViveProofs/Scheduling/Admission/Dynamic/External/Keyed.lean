-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Isolation

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Core.Native.ScalarC.Hosted (Catalog)
open Vive.C.Scalar.Foreign (Words)
namespace WordService
variable {frames : Catalog}

abbrev Accounts (σ : Type) := String → σ

def put (x : Accounts σ) (name : String) (v : σ) : Accounts σ := fun key => if key = name then v else x key

abbrev changed (x : Accounts σ) (name : String) (r : α × σ) := (r.1,put x name r.2)

@[simp] theorem put_existing : put x name (x name) = x := by
  funext k
  by_cases eq : k = name <;> simp [put,eq]

@[simp] theorem put_other (h : b ≠ a) : put x a v b = x b := by simp [put,h]

theorem put_swap (h : a ≠ b) : put (put x a v) b w = put (put x b w) a v := by
  funext k
  by_cases same : k = a <;> simp [put,same,h]

/-- Each raw symbol owns its own supplier state. A poll can
    inspect the operand words and its symbol's previous state. -/
def keyed (g : Generator σ) : Generator (Accounts σ) :=
  fun name args state => changed state name (g name args (state name))

theorem component (g : Generator σ) :
    build frames (keyed g) (.external name) args m state =
      (build frames g (.external name) args m (state name)).map (changed state name) := by
  unfold build poll
  dsimp only
  cases frames name
  · simp [changed,Except.map]
  · rfl

theorem commute_keys (g : Generator σ) (sep : a ≠ b) : Joint (build frames (keyed g)) (.external a) (.external b) := by
  intro args₁ args₂ m s v w x y go ga
  rw [component] at go ga
  cases l : build frames g (.external a) args₁ m (s a) <;> rw [l] at go
  · contradiction
  cases r : build frames g (.external b) args₂ m (s b) <;> rw [r] at ga
  · contradiction
  rename_i lx rx
  obtain ⟨v₁,x₁⟩ := lx
  obtain ⟨v₂,x₂⟩ := rx
  cases go
  cases ga
  refine ⟨put (put s a x₁) b x₂,?_,?_⟩
  · rw [component,put_other sep.symm,r]
    rfl
  · rw [component,put_other sep,l,put_swap sep]
    rfl

def different : Peers
  | .external a,.external b => a != b
  | _,_ => false

theorem by_symbol (g : Generator σ) : Cooperate (build frames (keyed g)) different := by
  intro a b ok
  cases a <;> cases b <;> try contradiction
  exact commute_keys g (bne_iff_ne.mp ok)

theorem split_keys (ok : shared p different) (g : Generator σ) : Arranged p (build frames (keyed g)) :=
  arrangement ok (by_symbol g)

end WordService

theorem Workers.per_symbol (c : Workers src p name target nominal) (ok : c.Admissible xs)
    (cover : shared p WordService.different) (g : WordService.Generator σ) :
    c.Coherent xs (WordService.build frames (WordService.keyed g)) :=
  ⟨WordService.split_keys cover g,ok⟩

end ViveProofs.Scheduling.Admission.Dynamic.External
