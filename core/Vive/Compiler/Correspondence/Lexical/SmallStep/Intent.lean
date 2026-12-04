-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Focus
import Vive.Compiler.Correspondence.Lexical.SmallStep.Layers
import Vive.Compiler.Correspondence.Lexical.SmallStep.Dispatch
import Vive.Compiler.Correspondence.Lexical.Borrowed.Congruence

/-! A finite lexical prefix reaches an observed request after
    some number of unfinished calls. Replacing a descriptor by
    an equivalent empty window preserves these observations. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace SmallStep
namespace Intent
open Borrowed (Channel Actuals EquivalentArgs)
variable {ch : Channel} {p : Borrowed.Program ch} {watch : Interest ch.carrier}

abbrev supply (p : Borrowed.Program ch) := replies p p.produces

def mark (p : Borrowed.Program ch) (w : Interest ch.carrier) (n : Nat) :=
  layer (dispatch p) (supply p) (fun _ => w) n

def finds (p : Borrowed.Program ch) (watch : Interest ch.carrier) (n : Nat) (key : String) (args : Actuals) (s : ch.carrier) :=
  Notices (supply p) (mark p watch n) (start p key args) s

def seeks (p : Borrowed.Program ch) (watch : Interest ch.carrier) (key : String) (args : Actuals) (m : ch.carrier) :=
  Visible (dispatch p) (fun _ => watch) (start p key args) m

theorem possible : seeks p watch key args s ↔ ∃ n, finds p watch n key args s :=
  Within.exact (satisfies (p := p) (calls := p.produces) fun h => returns_iff.mpr h) answers

def atomic : Request → Prop
  | .procedure .. => False
  | _ => True

theorem direct (h : atomic req) : mark p watch n site req args w ↔ watch req args w := by
  cases n with
  | zero => rfl
  | succ n =>
    refine ⟨?_,Or.inl⟩
    rintro (seen|⟨child,after_,start,hit⟩)
    · exact seen
    cases req <;> try contradiction
    all_goals obtain ⟨_,_,rfl⟩ := start; cases hit

variable {env : Activation}

theorem entered (hit : env.local_.resolve name = some key) (found : p key = some d)
    (roles : env.local_.decl.params.lends d.decl.params loans) (given : d.decl.params.supply env.roots loans args = some xs) :
    mark p watch (n+1) env (.procedure name loans) args w ↔ watch (.procedure name loans) args w ∨ finds p watch n key xs w := by
  constructor
  · rintro (seen | ⟨_,_,⟨_,_,_,named,decl,_,provided,rfl,rfl⟩,h⟩)
    · exact .inl seen
    cases Option.some.inj (hit.symm.trans named)
    cases Option.some.inj (found.symm.trans decl)
    cases Option.some.inj (given.symm.trans provided)
    exact .inr h
  · rintro (seen|call)
    · exact .inl seen
    · exact .inr ⟨_,_,⟨_,_,_,hit,found,roles,given,rfl,rfl⟩,call⟩

private def Agrees (w : Watch Activation ω) :=
  ∀ d a b, Roots.relates a b → ∀ req args m, w ⟨d,a⟩ req args m → w ⟨d,b⟩ req args m

private theorem replace (marks : Agrees tag) (e : EquivalentArgs xs ys)
    (found : Notices (supply p) tag (start p key xs) w) :
    Notices (supply p) tag (start p key ys) w := by
  unfold start at found ⊢
  split at found <;> try cases found
  rename_i decl h
  cases read : decl.decl.params.read xs <;> simp [read] at found
  · cases found
  rename_i pair
  obtain ⟨vs,a⟩ := pair
  obtain ⟨b,given,rel⟩ := e.formals read
  have response : ∀ e u v, supply p ⟨decl,a⟩ e u v → supply p ⟨decl,b⟩ e u v :=
    fun _ _ _ => Borrowed.Program.transport (p := p) (d := decl) (r := p.produces) (Borrowed.Program.congr p) rel
  simp only [given]
  exact Shadows.listens (left := supply p) (right := supply p) (i := ⟨decl,a⟩) (j := ⟨decl,b⟩) response (marks _ _ _ rel) found Shadows.invoke

private theorem agrees (n : Nat) : Agrees (mark p watch n) := by
  induction n with
  | zero => exact fun _ _ _ _ _ _ _ => id
  | succ n ih =>
    rintro d a b nearby req args m (h|⟨_,_,run,seen⟩)
    · exact .inl h
    cases req
    case procedure =>
      obtain ⟨key,callee,_,k,found,roles,given,rfl,rfl⟩ := run
      obtain ⟨ys,read,eq⟩ := Borrowed.Formals.supply_equivalent nearby given
      exact .inr ⟨_,_,⟨key,callee,ys,k,found,roles,read,rfl,rfl⟩,replace ih eq seen⟩
    all_goals obtain ⟨_,_,rfl⟩ := run; cases seen

theorem congruent (e : EquivalentArgs xs ys) : finds p watch n key xs s ↔ finds p watch n key ys s :=
  ⟨replace (agrees n) e,replace (agrees n) e.symm⟩

end Intent

end SmallStep

end Vive.Compiler.Correspondence.Lexical
