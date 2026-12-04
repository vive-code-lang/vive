-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Grants.Index
import ViveProofs.Effects.Environment.Masks

/-! At a registered public symbol the linked annotation is
    inherited or carries the published token list. The resolved
    procedure's annotation thus also satisfies the mask grammar. -/
namespace ViveProofs.Effects.Package.Grants
open Vive.Surface Vive.Surface.Package

def Legal (xs : Array Token) := Mask (mask (some xs))

theorem identical (tokens : Array Token) (ok : Legal tokens) (src : ann.getD #[] = tokens) : Mask (mask ann) := by
  unfold mask
  rw [src]
  exact ok

theorem Matches.written (h : Matches s f toks) (ok : Legal toks) : Mask (mask f.effects) := by
  cases h with
  | declared same_ _ => exact identical _ ok same_
  | inherited _ empty _ => rw [empty]; exact .inl rfl

def Forms (s : Scope) (xs : Forwarding.Units) := ∀ p d f toks, Physical.Present xs p d → d.value = .function f →
  Promise s d.name.text toks → Legal toks → Mask (mask f.effects)

theorem forwarded (src : Agreed s us) (coh : Coherent s) (ok : resolveForwards us s hdr = .ok out) : Forms s out := by
  intro path d fn toks mem val claim legal
  by_cases empty : Forwarding.requests us = #[]
  · rw [Physical.empty empty] at ok
    cases ok
    exact (src _ _ _ _ mem val claim).written legal
  obtain ⟨_,st,pass⟩ := (Physical.nonempty_iff empty).mp ok
  obtain ⟨decl,at_,rfl⟩ := before pass mem
  cases hit : st.resolved[decl.name.text]? <;> simp only [Resolve.forwardedDecl,hit] at claim val
  · exact (src _ _ _ _ at_ val claim).written legal
  cases DeclValue.function.inj val
  have expected := (src.table coh pass.declarations).resolved (pass.memo.1 _ _ hit) claim
  exact identical _ legal expected

theorem checked_form (pass : Admits xs ext pub m) (forms : Forms s xs) (promise : Promise s n toks) (legal : Legal toks) :
    Environment.Entries n m.functions.toList := by
  have plain : Inference.Persistence.Original n := by
    obtain ⟨_,_,_,_,_,_,rfl,_⟩ := promise
    exact Inference.Persistence.original_of_name (Preparation.member_dollar_free _ _ _)
  intro f mem eq
  obtain ⟨p,fn,hit,val⟩ := Prototypes.authored_function pass (Array.mem_toList.mp mem) (eq.symm ▸ plain)
  exact ⟨fn,val,forms p _ _ _ hit val (eq.symm ▸ promise) legal⟩

end ViveProofs.Effects.Package.Grants
