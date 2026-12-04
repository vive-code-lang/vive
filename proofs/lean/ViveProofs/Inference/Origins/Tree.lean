-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Formals
import ViveProofs.Surface.Rewrite.Tree

/-! Binding names and the shape of local scopes are retained by lexical call and annotation rewrites. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open ViveProofs.Surface
open Rewrite (Paired Ordered)

private theorem operand (r : Rewrite.Expression p a b) (m : e ∈ operands b) :
    ∃ x ∈ operands a, Rewrite.Expression p x e := by
  cases r <;> simp only [operands,List.mem_cons,List.not_mem_nil,or_false] at m ⊢
  case call h n args =>
    obtain ⟨x,m,edge⟩ := Paired.mem_right ⟨n,args⟩ (Array.mem_toList.mp m)
    exact ⟨x,Array.mem_toList.mpr m,edge⟩
  all_goals rcases m with rfl | rfl | rfl <;> simp [or_and_right, exists_or, Rewrite.Expression.name, *]

private theorem arm (r : Rewrite.Expression p x (.matchValue t e ys)) (m : (tag,ns,sep,body) ∈ ys) :
    ∃ orig xs before_, x = .matchValue t orig xs ∧ (tag,ns,sep,before_) ∈ xs ∧ Rewrite.Expression p before_ body := by
  cases r with
  | matchValue cond size arms =>
    obtain ⟨row,mem,rel⟩ := Paired.mem_right ⟨size,arms⟩ m
    cases rel with
    | mk val => exact ⟨_,_,_,rfl,mem,val⟩

theorem Expression.original (path : Expression bs e k tok) (r : Rewrite.Expression p x e) : Expression bs x k tok := by
  induction path generalizing x with
  | name visible => cases r; exact .name visible
  | operand m _ ih =>
    obtain ⟨y,mem,rel⟩ := Origins.operand r m
    exact .operand mem (ih rel)
  | declaration m n k =>
    obtain ⟨_,_,_,rfl,mem,_⟩ := Origins.arm r m
    exact .declaration mem n k
  | arm m _ ih =>
    obtain ⟨_,_,_,rfl,mem,val⟩ := Origins.arm r m
    exact .arm mem (ih val)

theorem input (r : Rewrite.Statement p a b) (m : e ∈ inputs b) : ∃ x ∈ inputs a, Rewrite.Expression p x e := by
  cases r <;> simp only [inputs,Option.toList,List.mem_cons,List.not_mem_nil,or_false] at m ⊢
  all_goals rcases m with rfl | rfl | rfl <;> simp [or_and_right, exists_or, Rewrite.Expression.name, *]

theorem advance (r : Rewrite.Statement p a b) : nextScope bs a = nextScope bs b := by cases r <;> rfl

theorem introduce (r : Rewrite.Statement p a b) (m : t ∈ declarations b) : t ∈ declarations a := by
  cases r <;> try exact m
  case matchValue input size cases_ =>
    obtain ⟨_,arm_,has⟩ := List.mem_flatMap.mp m
    obtain ⟨row,mem,same⟩ := Paired.mem_right ⟨size,cases_⟩ (Array.mem_toList.mp arm_)
    cases same
    exact List.mem_flatMap.mpr ⟨_,Array.mem_toList.mpr mem,has⟩

theorem child (r : Rewrite.Statement p a b) (m : (ns,vs) ∈ scopes bs b) :
    ∃ us, (ns,us) ∈ scopes bs a ∧ Rewrite.Block p us vs := by
  cases r <;> simp only [scopes,List.mem_cons,List.not_mem_nil,or_false] at m ⊢
  case matchValue _ size cases_ =>
    obtain ⟨_,arm_,eq⟩ := List.mem_map.mp m
    obtain ⟨row,mem,same⟩ := Paired.mem_right ⟨size,cases_⟩ (Array.mem_toList.mp arm_)
    cases same with
    | mk n body =>
      cases eq
      exact ⟨_,List.mem_map.mpr ⟨_,Array.mem_toList.mpr mem,rfl⟩,n,body⟩
  case branch _ nl left nr right =>
    rcases m with m|m <;> cases m
    · exact ⟨_,.inl rfl,nl,left⟩
    · exact ⟨_,.inr rfl,nr,right⟩
  all_goals cases m <;> exact ⟨_,rfl,by assumption,by assumption⟩

end ViveProofs.Inference.Origins
