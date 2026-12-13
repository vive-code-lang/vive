-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Codes
import ViveProofs.Grammar.Identifier
import Vive.Core.Result

namespace ViveProofs.Codes
open Vive.Surface.Frame
open Vive.Core.Result (bind_ok)

abbrev Entry := String × Nat

/-- A scalar member selects one integer-valued property of a built-in type. -/
def ScalarValue (raw : String) (n : Int) : Prop :=
  ∃ ty key member, raw.splitOn "." = [ty,key] ∧ Vive.Surface.NumericMember.named? key.trim = some member ∧
    scalarMember? Vive.Core.TypeExpr.builtinAtom ty.trim member = some (.integer n)

theorem integerMember_iff : integerMember? raw = some n ↔ ScalarValue raw n := by
  constructor
  · unfold integerMember?
    split
    · rename_i ty key names
      intro h
      obtain ⟨member,found,h⟩ := Option.bind_eq_some.mp h
      obtain ⟨v,value,h⟩ := Option.bind_eq_some.mp h
      cases v with
      | typed | query => cases h
      | integer =>
        cases h
        exact ⟨ty,key,member,names,found,value⟩
    · simp
  · rintro ⟨ty,key,member,names,found,value⟩
    simp [integerMember?,names,found,value]

/-- A nonnegative declaration value can come from a literal or built-in member. -/
def NaturalConstant (raw : String) (n : Nat) : Prop :=
  (∃ w, Vive.Core.wordLiteral? (Vive.Surface.number.decimal raw) = .ok (some w) ∧ w.toNat = n) ∨
  (Vive.Core.wordLiteral? (Vive.Surface.number.decimal raw) = .ok none ∧ ScalarValue raw (.ofNat n))

theorem constant_iff : integerConstant? raw = .ok (some (.ofNat n)) ↔ NaturalConstant raw n := by
  unfold integerConstant? NaturalConstant
  rw [← integerMember_iff]
  cases read : Vive.Core.wordLiteral? (Vive.Surface.number.decimal raw) with
  | error err => simp [read,bind,Except.bind]
  | ok value => cases value <;> simp [read,bind,Except.bind,pure,Except.pure]; omega

/-- An explicit word overrides the counter, including when it moves backward.
    The following implicit member receives one greater than the assigned value. -/
def Assigned (raw : String) (next : Nat) (k : String) (n : Nat) : Prop :=
  if raw.contains '=' then
    ∃ literal, raw.splitOn "=" = [k,literal] ∧ NaturalConstant literal n
  else k = raw ∧ n = next

theorem Assigned.unique (a : Assigned s x k v) (b : Assigned s x k' v') : k = k' ∧ v = v' := by
  unfold Assigned at a b
  split at a
  · rename_i h
    rw [if_pos h] at b
    obtain ⟨l,form,read⟩ := a
    obtain ⟨l',form',read'⟩ := b
    cases form.symm.trans form'
    have eq := (constant_iff.mpr read).symm.trans (constant_iff.mpr read')
    cases eq
    exact ⟨rfl,rfl⟩
  · simp_all

def Fresh (xs : List Entry) (k : String) (n : Nat) : Prop :=
  Grammar.Lexical.Name k ∧ k ∉ xs.map Prod.fst ∧ n < 2^64 ∧ n ∉ xs.map Prod.snd

/-- Declarative numbering over the authored token stream. Each step introduces
    one fresh name and one fresh value, and advances the counter from that value. -/
inductive Reads : List Entry → Nat → List String → List Entry → Nat → Prop
  | done : Reads xs n [] xs n
  | member (assigned : Assigned token n k i) (fresh : Fresh xs k i)
      (rest : Reads (xs ++ [(k,i)]) (i+1) tail ys out) : Reads xs n (token::tail) ys out

theorem Reads.unique (r : Reads xs n raw ys out) (s : Reads xs n raw zs last) : ys = zs ∧ out = last := by
  induction r generalizing zs last with
  | done => cases s; exact ⟨rfl,rfl⟩
  | member assigned _ _ ih =>
    cases s with
    | member other _ remaining =>
      obtain ⟨rfl,rfl⟩ := assigned.unique other
      exact ih remaining

theorem Reads.then_ (a : Reads xs n tokens ys m) (b : Reads ys m more zs stop) :
    Reads xs n (tokens ++ more) zs stop := by
  induction a with
  | done => exact b
  | member assigned fresh _ ih => exact .member assigned fresh (ih b)

theorem Reads.split (h : Reads xs n (tokens ++ rest) zs stop) :
    ∃ ys m, Reads xs n tokens ys m ∧ Reads ys m rest zs stop := by
  induction tokens generalizing xs n with
  | nil => exact ⟨_,_,.done,h⟩
  | cons x tail ih =>
    cases h with
    | member assigned fresh more =>
      obtain ⟨ys,m,a,b⟩ := ih more
      exact ⟨ys,m,.member assigned fresh a,b⟩

theorem Reads.retains (h : Reads xs n tokens ys m) : ∃ more, ys = xs ++ more ∧ more.length = tokens.length := by
  induction h with
  | done => exact ⟨[],by simp, rfl⟩
  | @member _ _ k i _ _ _ _ assigned _ _ ih =>
    obtain ⟨more,eq,sz⟩ := ih
    refine ⟨(k,i) :: more,?_,by simp [sz]⟩
    simpa using eq

/-- Appending declarations preserves the entire ordered prefix. -/
theorem Reads.compatible (a : Reads xs n tokens old m) (b : Reads xs n (tokens ++ rest) new stop) :
    ∃ entries, new = old ++ entries ∧ entries.length = rest.length := by
  obtain ⟨_,_,first,more⟩ := b.split
  obtain ⟨rfl,rfl⟩ := a.unique first
  exact more.retains

end ViveProofs.Codes
