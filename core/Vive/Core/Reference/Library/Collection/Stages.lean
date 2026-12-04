-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Reachable

/-! Compose declarative operations that have a normal result for
    every admissible input. The proof of a path supplies its result
    and the fact needed by the continuation. -/
namespace Vive.Core.Reference.Library.Collection

namespace Stages
open Adapter (Diagram)
abbrev Work (α) := Tree (Option α)
def ready (a : α) : Work α := .leaf (some a)
def avoid : Work α := .leaf none
def check (q : Question) (v : α) : Work α := .branch q (ready v) avoid
def step (s : Work α) (f : α → Work β) := s.bind (fun v => v.elim avoid f)
def finish (s : Work α) (f : α → Tree Outcome) := s.bind (fun v => v.elim Reachable.impossible f)
def Continues (r : Input) (t : Work α) (p : α → Prop) := ∃ v, t.eval (Question.test r)=some v ∧ p v
variable {r : Input} {p : α → Prop}
theorem supplied (h : p v) : Continues r (ready v) p := ⟨v,rfl,h⟩
theorem true_ (h : Question.test r q) (x : Continues r l p) : Continues r (.branch q l k) p := by
  simpa only [Continues,Diagram.eval,h,↓reduceIte] using x
theorem false_ (h : Question.test r q=false) (x : Continues r k p) : Continues r (.branch q l k) p := by
  simpa only [Continues,Diagram.eval,h,Bool.false_eq_true,↓reduceIte] using x
theorem checked (h : Question.test r q) (proved : p v) : Continues r (check q v) p := true_ h (supplied proved)
theorem Continues.then_ (x : Continues r s p) (y : ∀ a,p a → Continues r (f a) q) : Continues r (step s f) q := by
  obtain ⟨v,e,h⟩ := x
  simpa [Continues,step,Diagram.eval_bind,e] using y v h
def eval (r : Input) (args : Fields) (t : Tree Outcome) := (Contract.mk args t).spec r
theorem Continues.publish (x : Continues r s p) (y : ∀ a,p a → eval r args (f a)=spec) :
    eval r args (finish s f)=spec := by
  obtain ⟨v,e,h⟩ := x
  simpa [eval,finish,Contract.spec,Contract.answer,Diagram.eval_bind,e] using y v h
end Stages

end Vive.Core.Reference.Library.Collection
