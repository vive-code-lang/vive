-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Children.Projection
import ViveProofs.CoreSyntax.Call.Binding

/-! Within a child worker, each ordinary source operand remains
    at precisely the index used by its physical permit. The
    rewrite preserves the structured continuation and grants. -/
namespace ViveProofs.CoreSyntax.Policy.Children
open Vive.Core
open ExclusiveSlices (Child children forward)
open Vive.Source (Invocation)

inductive Inputs (fetch : String → Result Child) (root : String) : Nat → List String → List String → Prop
  | one (found : fetch x = .ok a) : Inputs fetch root 1 (x::tail) (root::a.first::a.count::tail)
  | two (left : fetch x = .ok a) (right : fetch y = .ok b) (distinct : a.name ≠ b.name) :
      Inputs fetch root 2 (x::y::tail) (root::a.first::a.count::b.first::b.count::tail)

theorem Inputs.suffix (h : Inputs fetch root c xs ys) : xs.drop c = ys.drop (1+2*c) := by cases h <;> rfl

theorem Inputs.ordinal (h : Inputs fetch root c xs ys) (ordinary : c ≤ j) : ys[j+c+1]? = xs[j]? := by
  have eq := congrArg (fun items : List String => items[j-c]?) h.suffix.symm
  simp only [List.getElem?_drop] at eq
  rwa [show 1+2*c+(j-c)=j+c+1 by omega,show c+(j-c)=j by omega] at eq

theorem Inputs.policy (h : Inputs fetch root c xs ys) (projected : Projection c ps qs) (mem : q ∈ qs) :
    ∃ p ∈ ps, c ≤ p.slot ∧ q = shifted c p ∧ ys[q.slot]? = xs[p.slot]? := by
  obtain ⟨p,in_,count,rfl⟩ := projected.selected.mp mem
  exact ⟨p,in_,count,rfl,h.ordinal count⟩

def rewrite (inv : Invocation) (target : String) (args : List String) : Invocation :=
  ⟨target,{inv.binding with operands := some args},inv.edge⟩

structure Sent (fetch : String → Result Child) (root dst : String) (caller target : Proc) (src out : Line) where
  inv : Invocation
  before : List String
  args : List String
  read : src.content.call? = .ok (some inv)
  bound : inv.binding.bind inv.target (ValueInputs.bindings caller) target.args.length = .ok before
  operands : Inputs fetch root (children target).length before args
  policy : Limit (children target).length src.effectLimit out.effectLimit
  issued : out = {src with issuedIn := none, content := .invoke (rewrite inv dst args), effectLimit := out.effectLimit}

private theorem receive {src : Line} (inv : Invocation)
    (ok : (do
      let limit ← src.effectLimit.mapM (project c)
      return {src with issuedIn := none, content := .invoke (rewrite inv dst args), effectLimit := limit} : Result Line) = .ok out) :
    Limit c src.effectLimit out.effectLimit ∧ out = {src with issuedIn := none, content := .invoke (rewrite inv dst args),effectLimit := out.effectLimit} := by
  obtain ⟨_,read,eq⟩ := Result.bind_ok ok
  cases Except.ok.inj eq
  exact ⟨limit_iff.mp read,rfl⟩

theorem forwarded (ok : forward fetch root dst caller callee src = .ok out) :
    Nonempty (Sent fetch root dst caller callee src out) := by
  unfold forward at ok
  obtain ⟨v,read,ok⟩ := Result.bind_ok ok
  cases v with
  | none => contradiction
  | some inv =>
    obtain ⟨args,bound,ok⟩ := Result.bind_ok ok
    split at ok
    · rename_i formal x tail arity
      obtain ⟨a,found,ok⟩ := Result.bind_ok ok
      obtain ⟨perm,issue⟩ := receive inv ok
      exact ⟨⟨inv,_,_,read,bound,by rw [arity]; exact .one found,perm,issue⟩⟩
    · rename_i l r x y tail arity
      obtain ⟨a,left,ok⟩ := Result.bind_ok ok
      obtain ⟨b,right,ok⟩ := Result.bind_ok ok
      split at ok
      · contradiction
      · rename_i distinct
        obtain ⟨perm,issue⟩ := receive inv ok
        exact ⟨⟨inv,_,_,read,bound,by rw [arity]; exact .two left right (by simpa using distinct),perm,issue⟩⟩
    · contradiction

end ViveProofs.CoreSyntax.Policy.Children
