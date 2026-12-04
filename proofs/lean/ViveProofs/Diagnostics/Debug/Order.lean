-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Sites
import Vive.Core.SSA.GraphOrigin

/-! Track the source-ordered subsequence of workers retained after call pruning. -/
namespace ViveProofs.Diagnostics.Debug
open Vive.Core

namespace CallPruning
open Optimizer

def declarations (xs : List CheckedProc) := xs.map (·.decl)

structure Revision (before after_ : CheckedProc) : Prop where
  decl : after_.decl = before.decl
  sites : SourcePC before.code after_.code
  graph : after_.graph.From before.graph

theorem Revision.refl (q : CheckedProc) : Revision q q := ⟨rfl,.refl _,.self⟩

theorem Revision.trans (x : Revision p q) (y : Revision q r) : Revision p r :=
  ⟨y.decl.trans x.decl,x.sites.trans y.sites,x.graph.trans y.graph⟩

/-- A source-ordered selection whose retained workers have the
    same declarations and PC extents. -/
inductive Order : List CheckedProc → List CheckedProc → Prop where
  | nil : Order [] []
  | skip (last : Order xs ys) : Order (x :: xs) ys
  | keep (same : Revision x y) (rest : Order xs ys) : Order (x :: xs) (y :: ys)

theorem Order.ofSublist (h : ys.Sublist xs) : Order xs ys := by
  induction h with
  | slnil => exact .nil
  | cons _ _ ih => exact .skip ih
  | cons₂ _ _ ih => exact .keep (.refl _) ih

theorem Order.refl (xs : List CheckedProc) : Order xs xs := .ofSublist (.refl xs)

theorem Order.trans (first : Order a b) (next : Order b c) : Order a c := by
  induction first generalizing c with
  | nil => exact next
  | skip _ ih => exact .skip (ih next)
  | keep same _ ih =>
    cases next with
    | skip more => exact .skip (ih more)
    | keep step rest => exact .keep (same.trans step) (ih rest)

theorem Order.prepend (xs : List CheckedProc) (h : Order ys zs) : Order (xs ++ ys) (xs ++ zs) := by
  induction xs with
  | nil => exact h
  | cons _ _ next => exact .keep (.refl _) next

theorem Order.sublist (h : Order xs ys) : (declarations ys).Sublist (declarations xs) := by
  induction h with
  | nil => exact .slnil
  | skip _ ih => exact .cons _ ih
  | @keep x y xs ys e _ ih =>
    change (y.decl :: declarations ys).Sublist (x.decl :: declarations xs)
    rw [e.decl]
    exact .cons₂ _ ih

theorem Order.member (h : Order xs ys) (mem : q ∈ ys) : ∃ p ∈ xs, Revision p q := by
  induction h with
  | nil => simp at mem
  | skip _ ih =>
    obtain ⟨p,m,e⟩ := ih mem
    exact ⟨p,List.mem_cons_of_mem _ m,e⟩
  | keep e _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_,List.mem_cons_self,e⟩
    obtain ⟨p,m,h⟩ := ih tail
    exact ⟨p,List.mem_cons_of_mem _ m,h⟩

theorem Order.loop {initial final : σ} (view : σ → Array CheckedProc)
    {step : CheckedProc × Nat → σ → Result (ForInStep σ)}
    (keep : ∀ x acc tr, step x acc = .ok tr → ∃ y q, tr = .yield y ∧
      (view y).toList = (view acc).toList ++ [q] ∧ Revision x.1 q)
    {xs : List CheckedProc} {i : Nat} (done : forIn (xs.zipIdx i) initial step = .ok final) :
    Order ((view initial).toList ++ xs) (view final).toList := by
  induction xs generalizing initial i with
  | nil => cases done; rw [List.append_nil]; exact .refl _
  | cons x xs ih =>
    rw [List.zipIdx_cons,List.forIn_cons] at done
    obtain ⟨_,first,tail⟩ := Result.bind_ok done
    obtain ⟨_,target,rfl,table,link⟩ := keep _ _ _ first
    have rest := ih tail
    rw [table,List.append_assoc] at rest
    exact (Order.prepend _ (.keep link (.refl xs))).trans rest

end CallPruning

end ViveProofs.Diagnostics.Debug
