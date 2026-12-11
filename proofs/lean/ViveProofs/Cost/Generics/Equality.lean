-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ValueType

/-! Charge one unit per pair of type constructors examined by equality
    and one per pair of nonempty nominal argument lists. A differing
    discriminator, length or child stops inspection of later children. -/
namespace ViveProofs.Cost.Generics

open Vive.Core

mutual
  /-- One unit per constructor and one per nominal argument list cell. -/
  def volume (ty : Ty) := 1 + match ty with
    | .named _ args => args.length + volumes args
    | .array _ t | .arrayPrefix _ t | .view _ t | .cell t | .buf t | .slots t | .compact t
    | .ref t | .slice t | .destinations t | .destination t => volume t
    | _ => 0

  def volumes : List Ty → Nat
    | [] => 0
    | t :: ts => volume t + volumes ts
end

theorem positive (t : Ty) : 1 ≤ volume t := by unfold volume; omega

private def parent (x : Bool × Nat) := (x.1,1+x.2)

mutual
  def compareTypes (p t : Ty) : Bool × Nat :=
    match p,t with
    | .named f xs, .named a ys => if f == a then parent (compareArgs xs ys) else (false,1)
    | .view u f, .view v a => if u == v then parent (compareTypes f a) else (false,1)
    | .array m f, .array n a | .arrayPrefix m f, .arrayPrefix n a => if m == n then parent (compareTypes f a) else (false,1)
    | .destinations f, .destinations a | .destination f, .destination a
    | .cell f, .cell a | .buf f, .buf a | .slots f, .slots a | .compact f, .compact a
    | .ref f, .ref a | .slice f, .slice a => parent (compareTypes f a)
    | _, _ => (Ty.beq p t,1)

  def compareArgs : List Ty → List Ty → Bool × Nat
    | [], [] => (true,0)
    | p :: ps, t :: ts =>
      let head := compareTypes p t
      if head.1 then
        let tail := compareArgs ps ts
        (tail.1,1+head.2+tail.2)
      else (false,1+head.2)
    | _, _ => (false,0)
end

theorem equality (p t : Ty) : (compareTypes p t).1 = (p == t) ∧ (compareTypes p t).2 ≤ volume t := by
  change (compareTypes p t).1 = Ty.beq p t ∧ _
  induction t using Ty.rec (motive_2 := fun ts => ∀ ps,
    (compareArgs ps ts).1 = Ty.beqArgs ps ts ∧ (compareArgs ps ts).2 ≤ ts.length + volumes ts) generalizing p
  case nil ps => cases ps <;> exact ⟨rfl, Nat.zero_le _⟩
  case cons t ts ht hs ps =>
    cases ps with
    | nil => exact ⟨rfl, Nat.zero_le _⟩
    | cons p ps =>
      specialize ht p
      specialize hs ps
      dsimp only [compareArgs, Ty.beqArgs]
      split <;> simp_all [volumes] <;> omega
  all_goals cases p <;> first
    | exact ⟨rfl, positive _⟩
    | dsimp only [compareTypes, Ty.beq]
      simp_all [parent, volume] <;> split <;> simp_all <;> omega

theorem equality_many (ps ts : List Ty) :
    (compareArgs ps ts).1 = Ty.beqArgs ps ts ∧ (compareArgs ps ts).2 ≤ ts.length + volumes ts := by
  -- A matching nominal constructor adds one visit to the argument comparison.
  have h := equality (.named "" ps) (.named "" ts)
  change (compareTypes _ _).1 = Ty.beq _ _ ∧ _ at h
  dsimp only [compareTypes, Ty.beq] at h
  simpa [volume, parent] using h

end ViveProofs.Cost.Generics
