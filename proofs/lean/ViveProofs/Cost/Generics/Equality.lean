-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations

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

private theorem measured :
    (∀ p t, (compareTypes p t).1 = Ty.beq p t ∧ (compareTypes p t).2 ≤ volume t) ∧
    (∀ ps ts, (compareArgs ps ts).1 = Ty.beqArgs ps ts ∧ (compareArgs ps ts).2 ≤ ts.length + volumes ts) := by
  apply compareTypes.mutual_induct
  all_goals intros
  all_goals simp_all (config := {zetaDelta := true}) [compareTypes,compareArgs,Ty.beq,Ty.beqArgs,parent,volume,volumes]
  all_goals first | omega | exact positive _ | (split <;> simp_all <;> omega)

theorem equality (p t : Ty) : (compareTypes p t).1 = (p == t) ∧ (compareTypes p t).2 ≤ volume t :=
  measured.1 p t

theorem equality_many (ps ts : List Ty) :
    (compareArgs ps ts).1 = Ty.beqArgs ps ts ∧ (compareArgs ps ts).2 ≤ ts.length + volumes ts :=
  measured.2 ps ts

end ViveProofs.Cost.Generics
