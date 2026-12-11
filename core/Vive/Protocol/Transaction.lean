-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Protocol.Rules
import Vive.Language
import Vive.Interface

/-! Execute a transaction in the standard machine and prove that each
operation, split and join respects its abstract phase. -/

namespace Vive.ProtocolLibrary

open Language (Effect)
open Interface.Settlement (Phase Network api invoke rep post)
open TaskProtocol.Transaction (terminal)

structure Event where
  network : Option Network := none
  cancel : Bool := false
  deriving Repr

structure Global where
  applied : Nat := 0
  receipts : List Resource.Receipt := []
  deriving Repr, DecidableEq

abbrev Local := Option Nat

def effect : Op → Local → Global → Event → Option (Effect Local Global)
  | .invoke a, some id, g, e =>
    match e.network with
    | none => some .wait
    | some reply => do
      let (b, applied) ← invoke a g.applied reply
      return .next b (some id) {g with applied}
  | .finish r, some id, g, _ =>
    some (.next true none {g with receipts := ⟨id, terminal r⟩ :: g.receipts})
  | .poll, x, g, e => some (.next (!e.cancel) x g)
  | _, _, _, _ => none

def runtime : Language.Runtime Local Op Unit Event Global where
  prim := effect
  split _ x := some (x, none)
  join _ l r := if r.isNone then some l else none

def Settled (id : Nat) (g : Global) : Prop :=
  ∃ r, g.receipts = [⟨id, terminal r⟩] ∧ post r g.applied

def World (id : Nat) (g : Global) : Prop :=
  g.applied ≤ 1 ∧ (g.receipts = [] ∨ Settled id g)

def Fits (id : Nat) (owns : Bool) : Ty → Local → Global → Prop
  | .empty, x, _ => owns = false ∧ x = none
  | .live p, x, g => owns = true ∧ x = some id ∧ g.receipts = [] ∧ rep p g.applied
  | .settled, x, g => owns = true ∧ x = none ∧ Settled id g

def model (id : Nat) : Language.Model Bool Ty Local Unit Global where
  rep := Fits id
  world := World id
  family _ d l r := l = d ∧ r = false
  acts d g h := d = false → g = h
  tolerates d g h := d = true → g = h

private theorem bounded (p : Phase) (h : rep p n) : n ≤ 1 := by
  cases p <;> simp_all [rep]

private theorem pick_arms (o : Interface.Outcomes Phase) (b : Bool) :
    Language.pick (arms o) b = (o.after b).map Ty.live := by cases b <;> rfl

private theorem prim_safe {id : Nat} {t : Ty} {d : Bool} {g : Global}
    {op : Op} {out : Arms} {x : Local} (ok : primRule op t = some out)
    (fit : Fits id d t x g) (valid : World id g) (e : Event) :
    effect op x g e = some .wait ∨ ∃ b y h u, effect op x g e = some (.next b y h) ∧
      Language.pick out b = some u ∧ Fits id d u y h ∧ World id h ∧ (d = false → g = h) := by
  cases op with
  | poll =>
    cases ok
    exact Or.inr ⟨!e.cancel, x, g, t, rfl, by cases e.cancel <;> rfl, fit, valid, fun _ => rfl⟩
  | invoke a =>
    cases t with
    | empty | settled => contradiction
    | live p =>
      obtain ⟨rfl, rfl, pending, state⟩ := fit
      cases rule : api.rule p a with
      | none => simp [primRule, rule] at ok
      | some o =>
        have hout : out = arms o := by simpa [primRule, rule, eq_comm] using ok
        subst out
        cases replied : e.network with
        | none => exact Or.inl (by simp [effect, replied])
        | some net =>
          obtain ⟨b, n, q, step, arm, hs⟩ := Interface.Settlement.implements.step p a o _ net state rule
          refine Or.inr ⟨b, some id, {g with applied := n}, .live q, ?_, ?_, ?_, ?_, by simp⟩
          · simp [effect, replied, step]
          · simp [pick_arms, arm]
          · exact ⟨rfl, rfl, pending, hs⟩
          · exact ⟨bounded q hs, Or.inl pending⟩
  | finish r =>
    cases t with
    | empty | settled => contradiction
    | live p =>
      obtain ⟨rfl, rfl, pending, state⟩ := fit
      by_cases h : api.finish p r = true
      · have hout : out = (some Ty.settled, none) := by simpa [primRule, h, eq_comm] using ok
        subst out
        have post' := Interface.Settlement.implements.exit p r _ state h
        have final : Settled id {g with receipts := ⟨id, terminal r⟩ :: g.receipts} :=
          ⟨r, by simp [pending], post'⟩
        exact Or.inr ⟨true, none, _, .settled, rfl, rfl, ⟨rfl, rfl, final⟩,
          ⟨valid.1, Or.inr final⟩, by simp⟩
      · simp [primRule, h] at ok

theorem laws (id : Nat) : Language.Laws rules runtime (model id) where
  widen := by
    intro d s t x g fit here
    obtain rfl : s = t := by simpa [rules] using fit
    exact here
  refl := fun _ _ _ => rfl
  stable := by
    intro d t x g h tol fit
    cases t with
    | empty => exact fit
    | live _ | settled => rwa [← tol fit.1]
  descend := by
    intro k d l r g h fam tol
    obtain ⟨rfl,rfl⟩ := fam
    exact ⟨tol, by simp [model]⟩
  left := by
    intro k d l r g h fam act
    obtain ⟨rfl,rfl⟩ := fam
    exact ⟨act, by simp [model]⟩
  right := by
    intro k d l r g h fam act
    obtain ⟨rfl,rfl⟩ := fam
    have same := act rfl
    exact ⟨fun _ => same, fun _ => same⟩
  primitive := fun ok fit valid => prim_safe ok fit valid _
  partition := by
    intro k d t l r x g h fit _
    obtain ⟨rfl, rfl⟩ : t = l ∧ Ty.empty = r := by simpa [rules] using h
    exact ⟨x, none, d, false, rfl, ⟨rfl,rfl⟩, fit, ⟨rfl,rfl⟩⟩
  recombine := by
    intro k d l r lt rt t x y g ok fam hl hr _
    obtain ⟨rfl,rfl⟩ := fam
    by_cases empty : rt = Ty.empty
    · subst rt
      obtain ⟨_, rfl⟩ := hr
      obtain rfl : lt = t := by simpa [rules] using ok
      exact ⟨x, rfl, hl⟩
    · simp [rules, empty] at ok

end Vive.ProtocolLibrary
