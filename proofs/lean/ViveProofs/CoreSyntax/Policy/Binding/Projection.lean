-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Binding.Named

/-! Recover a selected call in its original caller. Both branches
    preserve the original grant list and continuation. Each permit
    in the final limit refers to the corresponding source input. -/
namespace ViveProofs.CoreSyntax.Policy.Binding
open Vive.Core
open Vive.Source (Invocation)
open Effects (Permit)
open Transport (Direct)
open ExclusiveSlices (Child)

def select (v : Invocation) (names : List String) (arity : Nat) := v.binding.operands.getD (names.take arity)

theorem inputs_eq (ok : v.binding.bind target formals n = .ok args) : select v formals n = args := by
  obtain ⟨_,named | ⟨none_,rfl⟩⟩ := Call.bind_iff.mp ok
  · simp [select,named]
  · simp [select,none_]

inductive Corresponds (caller : Proc) (a b : Invocation) (ps : List Permit) : List Permit → Prop where
  | same (binding : a.binding = b.binding) : Corresponds caller a b ps ps
  | child (n : Nat) (target : Proc) (child : (ExclusiveSlices.children target).length = n)
      (root : String) (fetch : String → Result Child) (xs ys : List String)
      (authored : select a (ValueInputs.bindings caller) target.args.length = xs)
      (issued : b.binding.operands = some ys)
      (arguments : Children.Inputs fetch root n xs ys) (limits : Children.Projection n ps qs) :
      Corresponds caller a b ps qs

theorem Link.policy (path : Link caller src dst) (plain : Direct src) (limit : src.effectLimit = some ps)
    (read : dst.content.call? = .ok (some inv)) :
    ∃ v qs, src.content.call? = .ok (some v) ∧ v.edge = inv.edge ∧ v.binding.grants = inv.binding.grants ∧
      dst.effectLimit = some qs ∧ Corresponds caller v inv ps qs := by
  obtain ⟨pre,rel,step_⟩ := path
  have eq := congrArg Line.effectLimit rel.sameLine
  have first : pre.effectLimit = some ps := eq.trans limit
  cases step_ with
  | same =>
    obtain ⟨v,site,binding,edge⟩ := rel.original plain read
    exact ⟨v,ps,site,edge,congrArg Vive.Source.Call.grants binding,first,.same binding⟩
  | @send fetch root key target out sent =>
    obtain ⟨v,site,binding,edge⟩ := rel.original plain sent.read
    have policy := sent.policy
    rw [first] at policy
    obtain ⟨qs,here,selected⟩ := policy.applied
    have args := inputs_eq sent.bound
    have grants := congrArg Vive.Source.Call.grants binding
    unfold select at args
    rw [←binding] at args
    rw [sent.issued] at read
    cases Option.some.inj (Except.ok.inj read)
    exact ⟨v,qs,site,edge,grants,here,
      .child _ target rfl root fetch _ _ args rfl sent.operands selected⟩

def Related (xs ys : List String) (ps qs : List Permit) :=
  ∀ q ∈ qs, ∃ p ∈ ps, q.effect = p.effect ∧ q.fields = p.fields ∧ ys[q.slot]? = xs[p.slot]?

theorem Corresponds.written (h : Corresponds caller a b ps qs) (written : a.binding.operands = some names) :
    ∃ args, b.binding.operands = some args ∧ Related names args ps qs := by
  cases h with
  | same eq => exact ⟨names,by rwa [←eq],fun q mem => ⟨q,mem,rfl,rfl,rfl⟩⟩
  | child n callee _ root get_ xs ys before after operands limits =>
    simp only [select,written,Option.getD_some] at before
    subst xs
    refine ⟨ys,after,fun q mem => ?_⟩
    obtain ⟨p,src,_,rfl,same⟩ := operands.policy limits mem
    exact ⟨p,src,rfl,rfl,same⟩

end ViveProofs.CoreSyntax.Policy.Binding
