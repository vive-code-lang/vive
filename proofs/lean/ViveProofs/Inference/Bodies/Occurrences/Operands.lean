-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Syntax
import ViveProofs.Inference.Bodies.Occurrences.Flow
import ViveProofs.Inference.Bodies.Occurrences.Unique
import ViveProofs.Inference.Bodies.Conversions.DiscoveryRules.Ordinary

/-! Every lexical typing determines an occurrence
    derivation whose ordered operand types are exactly
    those used by the source typing judgment. -/
namespace ViveProofs.Inference.Bodies.Occurrences
open Vive.Surface Vive.Surface.Elaboration Unification

private theorem unary_eq (h : unaryRule op e path t u ds) :
    u = t ∧ (unaryTail op t).operands = operands ds := by
  unfold unaryRule at h
  by_cases eq : op.text = "!"
  · rw [if_pos eq] at h
    simp [h.2.1,h.2.2,operands,unaryTail,eq,record]
  · rw [if_neg eq] at h
    simp [h.1,h.2,operands,unaryTail,eq,record,demand]

private theorem binary_eq (op : NumericOperator t.text) (h : binaryRule t path (x,y) ty ds) :
    x = y ∧ (logic t → x = boolTy) ∧ (binaryTail t x ty).operands = operands ds := by
  have g : logic t = false := Bool.eq_false_iff.mpr (fun test => Predicates.only (.inl test) op)
  refine ⟨h.1,by simp [g],?_⟩
  rw [h.2.2]
  change _ = operands (⟨path,t.toSite,.numeric,x⟩ :: if wrapping t then [⟨path,t.toSite,.wrapping,x⟩] else [])
  by_cases wrap : wrapping t <;> simp [binaryTail,operands,wrap,g,demand,record]

private theorem predicate_eq (op : Predicates.Operator t.text) (h : Predicates.rule t path (x,y) ty ds) :
    x = y ∧ (logic t → x = boolTy) ∧ (binaryTail t x ty).operands = operands ds := by
  unfold Predicates.rule at h
  rcases op with g|g
  · rw [if_pos g] at h
    change logic t = true at g
    exact ⟨h.1.trans h.2.1.symm,fun _ => h.1,by simp [binaryTail,h.2.2.2,operands,g,record]⟩
  have no := (Predicates.equal_plain g).1
  rw [no] at h
  change logic t = false at no
  have nw : wrapping t = false := by
    simp only [Predicates.equality,Bool.or_eq_true,beq_iff_eq] at g
    rcases g with g|g <;> simp [wrapping,g]
  exact ⟨h.1,by simp [no],by simp [binaryTail,h.2.2,operands,no,nw,demand,record]⟩

def At (reg : Catalog) (expr : Expr) (t : Ty) (ds : List Demand) := ∃ p, Value reg expr t p ∧ p.operands = operands ds

@[simp] theorem operand_append (a b) : operands (a ++ b) = operands a ++ operands b := List.map_append ..

private theorem pair (l : At reg a x ds) (r : At reg b y uses)
    (h : x = y ∧ (logic op → x = boolTy) ∧ (binaryTail op x ty).operands = operands other) :
    At reg (.binary op a b) ty (ds ++ uses ++ other) := by
  obtain ⟨rfl,s,t⟩ := h
  obtain ⟨_,v,e⟩ := l
  obtain ⟨_,w,f⟩ := r
  exact ⟨_,.binary v w s,by simp [e,f,t]⟩

mutual
  theorem typed_with (h : Conversions.Value dest p w e ty hs ds) : At (withDomains dest w.procedures) e ty ds := by
    cases h with
    | literal => exact ⟨_,.literal,rfl⟩
    | boolean => exact ⟨_,.boolean,rfl⟩
    | «local» _ => exact ⟨_,.name,rfl⟩
    | unary _ x law =>
      obtain ⟨rfl,v⟩ := unary_eq law
      obtain ⟨_,s,e⟩ := typed_with x
      exact ⟨_,.unary s,by simp [v,e]⟩
    | binary op x y law => exact pair (typed_with x) (typed_with y) (binary_eq op law)
    | predicate op x y law => exact pair (typed_with x) (typed_with y) (predicate_eq op law)
    | call head c args =>
      obtain ⟨_,v,eq⟩ := supplied_with args
      exact ⟨_,.call head c v,by simp [eq,proc,record]⟩
    | convert target x =>
      obtain ⟨p,r,eq⟩ := typed_with x
      exact ⟨_,.convert target r,by simp only [needs,operand_append,eq]; rfl⟩

  theorem supplied_with (args : Conversions.Arguments dest p w es ts hs ds) : ∃ r, Arguments (withDomains dest w.procedures) es ts r ∧ r.operands = operands ds := by
    cases args with
    | nil => exact ⟨_,.nil,rfl⟩
    | cons x xs =>
      obtain ⟨_,v,e⟩ := typed_with x
      obtain ⟨_,w,h⟩ := supplied_with xs
      exact ⟨_,.cons v w,by simp [e,h,save]⟩
end

theorem typed (h : Typed p w e ty ds) : At w.procedures e ty ds :=
  typed_with (Conversions.DiscoveryRules.lift_value h)

theorem supplied (args : Args p w es ts ds) : ∃ r, Arguments w.procedures es ts r ∧ r.operands = operands ds :=
  supplied_with (Conversions.DiscoveryRules.lift_arguments args)

end ViveProofs.Inference.Bodies.Occurrences
