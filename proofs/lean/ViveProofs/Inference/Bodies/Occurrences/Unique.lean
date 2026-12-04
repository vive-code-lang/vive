-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Syntax
import ViveProofs.Inference.Bodies.Occurrences.Compare

/-! The shared contracts and ordered operands determine
    one annotation for every occurrence. Boolean operators
    supply their own input type, while arithmetic and
    equality comparisons read it from their requirements. -/
namespace ViveProofs.Inference.Bodies.Occurrences
open Vive.Surface Vive.Surface.Elaboration Unification

private theorem output {tag : Ty → Receipt} (len : (tag t).operands.length = (tag u).operands.length) :
    Compared (t = u) (tag t) (tag u) := ⟨len,fun eq _ => congrArg tag eq⟩

private theorem unary (op t u) : Compared (t = u) (unaryTail op t) (unaryTail op u) := by
  apply output
  unfold unaryTail
  split <;> rfl

mutual
  theorem Value.agreement (h : Value reg e t x) (k : Value reg e u y) : Compared (t = u) x y := by
    cases h with
    | literal =>
      cases k
      exact ⟨rfl,fun eq _ => by rw [eq]⟩
    | boolean => cases k; exact .refl _
    | name => cases k; exact output rfl
    | unary a =>
      cases k with
      | unary b => exact (a.agreement b).then (Occurrences.unary ..)
    | binary l r guard_ =>
      cases k with
      | binary a b other => exact ((l.agreement a).then (r.agreement b)).binary guard_ other
    | call spec_ hit args =>
      cases k with
      | convert bad _ => cases spec_.symm.trans bad
      | call _ found other =>
        obtain ⟨rfl,rfl⟩ := Contract.mk.inj (Option.some.inj (hit.symm.trans found))
        exact ((args.agreement other).guard (fun _ => rfl)).then (.refl _)
    | convert head val =>
      cases k with
      | call bad _ _ => cases head.symm.trans bad
      | convert hit arg =>
        cases Option.some.inj (head.symm.trans hit)
        exact ((val.agreement arg).single (fun _ => rfl)).guard (fun _ => True.intro)

  theorem Arguments.agreement (h : Arguments reg es ts x) (k : Arguments reg es us y) : Compared (ts = us) x y := by
    cases h with
    | nil => cases k; exact .refl _
    | cons v vs =>
      cases k with
      | cons p ps =>
        exact (((v.agreement p).guard (fun eq => (List.cons.inj eq).1)).then (.refl _)).then
          ((vs.agreement ps).guard (fun eq => (List.cons.inj eq).2))
end

theorem Value.same (h : Value reg e t x) (k : Value reg e t y) : Compared True x y :=
  (h.agreement k).guard (fun _ => rfl)

private theorem assigned {n : Token} (h : Compared (t = u) p q) : Compared True (assignment n e t p) (assignment n e u q) := by
  have prem : Compared (t = u) (label n t) (label n u) := output rfl
  exact (prem.then h).single (f := fun r => save e ++ demand r) (fun _ => rfl)

mutual
  theorem Command.agreement (h : Command reg ret st x) (k : Command reg ret st y) : Compared True x y := by
    cases h with
    | result a => cases k with | result b => exact (a.same b).then (.refl _)
    | bind a => cases k with | bind b => exact (a.agreement b).single (fun _ => rfl)
    | assign a => cases k with | assign b => exact assigned (a.agreement b)
    | branch a l r =>
      cases k with
      | branch b x y => exact ((a.same b).then (l.agreement x)).then (r.agreement y)
    | loop t a => cases k with | loop u b => exact (t.same u).then (a.agreement b)
    | count t a =>
      cases k with
      | count u b => exact ((t.agreement u).single (fun _ => rfl)).then (a.agreement b)
    | transfer => cases k; exact .refl _

  theorem Script.agreement (h : Script reg ret sts x) (k : Script reg ret sts y) : Compared True x y := by
    cases h with
    | nil => cases k; exact .refl _
    | cons a b => cases k with | cons p q => exact (a.agreement p).then (b.agreement q)
end

end ViveProofs.Inference.Bodies.Occurrences
