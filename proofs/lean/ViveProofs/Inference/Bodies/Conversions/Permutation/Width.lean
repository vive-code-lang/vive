-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Permutation.Sizes

/-! A lexical body has fixed trace lengths across all
    of its interpretations. Reordering procedures
    can therefore address each trace within its body. -/
namespace ViveProofs.Inference.Bodies.Conversions.Permutation
open Vive.Surface Vive.Surface.Elaboration Unification

open Scripts (Step Block)
open Groups (Law Procedure)

mutual
  theorem step_size (h : Step dest cfg w a flag z hs xs) (k : Step dest cfg' v a flag' u ks ys) :
      hs.length = ks.length ∧ xs.length = ys.length :=
    match h with
    | .ret x => by cases k with | ret y => exact value x y
    | .binding x _ _ => by cases k with | binding y _ _ => have ⟨l,r⟩ := value x y; simp [l,r]
    | .assignment _ _ x => by cases k with | assignment _ _ y => have ⟨l,r⟩ := value x y; simp [l,r]
    | .branch x l r => by
      cases k with
      | branch y a b =>
        have ⟨ax,ay⟩ := value x y
        have ⟨lx,ly⟩ := block_size l a
        have ⟨rx,ry⟩ := block_size r b
        simp [ax,ay,lx,ly,rx,ry]
    | .loop x l => by
      cases k with
      | loop y a =>
        have ⟨ax,ay⟩ := value x y
        have ⟨lx,ly⟩ := block_size l a
        simp [ax,ay,lx,ly]
    | .count x l => by
      cases k with
      | count y a =>
        have ⟨ax,ay⟩ := value x y
        have ⟨lx,ly⟩ := block_size l a
        simp [ax,ay,lx,ly]
    | .transfer _ => by cases k; exact ⟨rfl,rfl⟩
  termination_by sizeOf a
  decreasing_by all_goals simp_wf; simp only [array_size]; omega

  theorem block_size (h : Block dest cfg w as flag z hs xs) (k : Block dest cfg' v as flag' u ks ys) :
      hs.length = ks.length ∧ xs.length = ys.length :=
    match h with
    | .empty => by cases k; exact ⟨rfl,rfl⟩
    | .done a => by
      cases k with
      | done b => exact step_size a b
      | next b rest => cases rest; simpa using step_size a b
    | .next a s => by
      cases k with
      | done b => cases s; simpa using step_size a b
      | next b t =>
        have ⟨ax,ay⟩ := step_size a b
        have ⟨lx,ly⟩ := block_size s t
        simp [ax,ay,lx,ly]
  termination_by sizeOf as
end

structure Regular (rule : Law) : Prop where
  size : ∀ {a w v hs ks ds us}, rule a w hs ds → rule a v ks us → hs.length = ks.length ∧ ds.length = us.length

theorem regular : Regular (Procedure dest env binder) := by
  constructor
  rintro _ _ _ _ _ _ _ ⟨_,_,_,eq,_,_,_,x⟩ ⟨_,_,_,other,_,_,_,y⟩
  cases FunctionBody.statements.inj (other.symm.trans eq)
  exact block_size x y

end ViveProofs.Inference.Bodies.Conversions.Permutation
