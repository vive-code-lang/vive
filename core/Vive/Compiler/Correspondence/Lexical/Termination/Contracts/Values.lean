-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Contracts.Script
import Vive.Compiler.Correspondence.Lexical.Termination.Symbolic.Profiles

/-! A callee summary transforms the symbolic input supplied at a request.
    Successful responses retain the promises proved for that declaration.
    The caller's active guards and restored packet remain in scope. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
namespace Contracts
open Symbolic

structure Supplier where
  spec : Spec
  responses : PacketForm → Cases PacketForm
  covers : ∀ {v p args ws}, PacketForm.Fits v p args → spec args ws → Possible v (responses p) (fun q => q.Fits v ws)

def unrestricted : Supplier where
  spec := fun _ _ => True
  responses := fun _ => unit .any
  covers := fun _ _ => Possible.unit .any

abbrev Services := String → Supplier

def law (d : Services) := declares (fun name => (d name).spec)

def selected (d : Services) : Request → Supplier
  | .procedure n ls => if Plain ls then d n else unrestricted
  | _ => unrestricted

private theorem applies {d : Services} (h : law d ⟨target,args,some ws⟩) : (selected d target).spec args ws := by
  cases target <;> try exact True.intro
  unfold selected
  simp only
  split <;> first | exact h ‹_› | exact True.intro

structure Outcomes (d : Services) (env : Environment) (e : Scalar) where
  cases_ : Cases PacketForm
  checked : ∀ {v s log xs}, Symbolic.Fits v env s → (e.value s).Run log (some xs) → Checked (law d) log →
    Possible v cases_ (fun p => p.Fits v xs)

namespace Outcomes
def simple (out : Summary env e) : Outcomes d env e := ⟨out.cases_,fun ok run _ => out.covers ok run⟩

def invoke (target : Request) (args : Outputs.Group env xs) : Outcomes d env (.invoke target xs) where
  cases_ := follow args.cases_ (selected d target).responses
  checked := by
    intro v s log ws env run h
    rw [Scalar.value] at run
    obtain ⟨input,l,_,lhs,called,rfl⟩ := (Computation.run_thenSome ..).mp run
    cases called with
    | ask done =>
      cases done
      have claim := applies (target := target) (args := input) (ws := ws) (h _ (by simp))
      exact (args.covers env lhs).follow fun p val => (selected d target).covers val claim

private theorem split_ (h : Checked rule (xs++ys)) : Checked rule xs ∧ Checked rule ys :=
  ⟨fun _ hit => h _ (List.mem_append_left _ hit),fun _ hit => h _ (List.mem_append_right _ hit)⟩

def bind (n : Binding) (first : Outcomes d env x) (next : ∀ p, Outcomes d (env.add n p) body) :
    Outcomes d env (.withVar n x body) where
  cases_ := follow first.cases_ (fun p => (next p).cases_)
  checked := by
    intro _ _ _ _ scope run ok
    rw [Scalar.value] at run
    obtain ⟨_,_,_,a,b,rfl⟩ := (Computation.run_thenSome ..).mp run
    obtain ⟨lhs,rhs⟩ := split_ ok
    exact (first.checked scope a lhs).follow fun p fit => (next p).checked (scope.add fit) b rhs

def select (condition : Summary env test) (yes : Outcomes d env y) (no : Outcomes d env n) : Outcomes d env (.choose test y n) where
  cases_ := follow (readOne condition.cases_) (fun t => assume_ t true yes.cases_ ++ assume_ t false no.cases_)
  checked := by
    intro v s tr ws scope go log
    rw [Scalar.value] at go
    obtain ⟨x,_,_,run,end_,rfl⟩ := (Computation.run_thenSome ..).mp go
    have right := (split_ log).2
    apply (Outputs.word (out := condition) scope run).follow
    intro t known
    split at end_
    · exact ((yes.checked scope end_ right).assume_ known (by simp_all)).left
    · exact ((no.checked scope end_ right).assume_ known (by simp_all)).right

end Outcomes

def infer (d : Services) (env : Environment) : (e : Scalar) → Outcomes d env e
  | .invoke target args => .invoke target (group env args)
  | .withVar n e b => .bind n (infer d env e) (fun p => infer d (env.add n p) b)
  | .choose test y n => .select (explore env test) (infer d env y) (infer d env n)
  | expr => .simple (explore env expr)

end Contracts

end Termination

end Vive.Compiler.Correspondence.Lexical
