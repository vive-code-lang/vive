-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Slice.Layout

/-! A recipe selection is an order-preserving projection of the
    emitted units, boundary facts and corresponding read receipts. -/
namespace ViveProofs.Packages.Slice
open Vive.Core Vive.Compiler.Package
open ViveProofs.Packages.Units (Row)

variable {l : Placement} {o : RecipeOptions} {es : List Export} {ws hs : List Row}
  {out : LinkPlan} {names : List String}

def result (l : Placement) (ws hs : List Row) : LinkPlan := {
  units := (ws ++ hs).reverse.map Prod.fst, uses := (ws ++ hs).reverse.map Units.uses
  nodes := l.nodes, reads := l.workers.reads, specialized := !l.workers.named.isEmpty, singleUses := l.singleUses.names
  facts := l.entries.map (fun n => (n,l.facts.read n)), bankRoots := l.convention.bankRoots }

theorem result_eq (h : Products.Assembled l es o out ws hs) : out = result l ws hs := by
  unfold result
  rw [←h.recipes,←h.uses,←h.nodes,←h.sources,←h.specialized,←h.boundaries,←h.banks,←h.single]

theorem produced (h : Products.Produced l es o ws hs) : l.link es o = .ok (result l ws hs) := by
  obtain ⟨out,made⟩ := Products.accepted.mpr ⟨ws,hs,h⟩
  obtain ⟨workers,hosts,r⟩ := Products.linked made
  cases Except.ok.inj (h.workers.symm.trans r.workers)
  cases Except.ok.inj (h.hosts.symm.trans r.hosts)
  rw [←result_eq r]; exact made

def select (names : List String) (out : LinkPlan) :=
  {out with
    units := out.units.filter (keep names ·.symbol)
    facts := out.facts.filter (keep names ·.1)
    uses := out.uses.filter (keep names ·.1)}

def chosen (names : List String) (row : Row) := keep names row.1.symbol

private theorem filtered {f : α → Result β} {a : α → Bool} {b : β → Bool} {xs : List α}
    (match_ : ∀ x y, f x = .ok y → a x = b y) (all : xs.mapM f = .ok ys) :
    (xs.filter a).mapM f = .ok (ys.filter b) := by
  induction xs generalizing ys with
  | nil => cases all; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at all
    obtain ⟨y,first,more⟩ := Result.bind_ok all
    obtain ⟨zs,rest,done⟩ := Result.bind_ok more
    cases done
    rw [List.filter_cons,List.filter_cons,match_ x y first]
    cases b y <;> simp [ih rest,List.mapM_cons,first,bind,Except.bind,pure,Except.pure]

theorem project (whole : Products.Produced l es o ws hs) (all : l.mask = none) :
    Products.Produced (trim l names) es o (ws.filter (chosen names)) (hs.filter (chosen names)) := by
  constructor
  · rw [worker]
    refine filtered ?_ whole.workers
    rintro x ⟨r,u⟩ got
    obtain ⟨_,cert⟩ := WorkerRecipe.built got
    simp only [chosen,cert.symbol]
  · rw [hosts _ all,host]
    refine filtered ?_ whole.hosts
    rintro x ⟨r,u⟩ got
    simp only [chosen,(HostRecipe.built got).symbol]
  · rw [←List.filter_append]
    exact whole.compatible.filter _

theorem result_selected :
    result (trim l names) (ws.filter (chosen names)) (hs.filter (chosen names)) = select names (result l ws hs) := by
  simp only [result,select,trim,←List.filter_append,←List.filter_reverse,List.filter_map]
  rfl

theorem linked (made : l.link es o = .ok out) (all : l.mask = none) :
    (trim l names).link es o = .ok (select names out) := by
  obtain ⟨_,_,h⟩ := Products.linked made
  rw [result_eq h,←result_selected]
  exact produced (project h.toProduced all)

end ViveProofs.Packages.Slice
