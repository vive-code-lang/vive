-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Receipts.Host
import ViveProofs.Packages.Slice

/-! Retain an arbitrary collection of host and worker payloads from a
    previous link. The requested members may live in a smaller graph. -/
namespace ViveProofs.Packages.Receipts
open Vive.Core Vive.Compiler.Package
open Slice (Equivalent)

variable {l r : Placement} {o : RecipeOptions} {u : UnitReads} {v : Recipe} {names : List String}
  {es : List Export} {out : LinkPlan} {ws hs : List Units.Row}

structure Retained (l r : Placement) (es : List Export) (out : LinkPlan) (names : List String) : Prop where
  records : l.workers.graph.records = r.workers.graph.records
  inputs : ∀ n used, n ∈ names → (n,used) ∈ out.uses → Inputs l r used
  workers : ∀ n, n ∈ names → n ∈ l.entries → Policy l r n
  hosts : ∀ e used, e.symbol ∈ names → (e.symbol,used) ∈ out.uses → e ∈ l.hosts es → Host l r e used

structure Unchanged (l r : Placement) (es : List Export) (o : RecipeOptions) (out : LinkPlan)
    (names : List String) : Prop extends Retained l r es out names where
  tables : ∀ n used, n ∈ names → (n,used) ∈ out.uses → Tables l r o used
  privatePlan : ∀ n used, n ∈ names → (n,used) ∈ out.uses → n ∈ l.entries → Optimization l r o n used
  publicPlan : ∀ e used, e.symbol ∈ names → (e.symbol,used) ∈ out.uses → e ∈ l.hosts es →
    l.hostDefinition e → Optimization l r o (HostRecipe.root l e) used

theorem Retained.plain (h : Retained l r es out names) (off : o.optimize = false) : Unchanged l r es o out names :=
  ⟨h,fun _ _ _ _ => .plain off,fun _ _ _ _ _ => .plain off,fun _ _ _ _ _ _ => .plain off⟩

private theorem same_map {f g : α → Result β} {xs : List α} (ok : xs.mapM f = .ok ys)
    (each : ∀ x ∈ xs, ∀ y ∈ ys, f x = .ok y → g x = .ok y) : xs.mapM g = .ok ys := by
  induction xs generalizing ys with
  | nil => exact ok
  | cons x xs ih =>
    rw [List.mapM_cons] at ok ⊢
    obtain ⟨v,got,more⟩ := Result.bind_ok ok
    obtain ⟨vs,tail,done⟩ := Result.bind_ok more
    cases done
    have first := each _ List.mem_cons_self _ List.mem_cons_self got
    have rest := ih tail (fun a ha b hb => each a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
    simp [first,rest,bind,Except.bind,pure,Except.pure]

structure Payloads (prior current : LinkPlan) : Prop where
  units : Equivalent current.units prior.units
  uses : Equivalent current.uses prior.uses

theorem Unchanged.link (h : Unchanged l r es o out names) (old : Products.Assembled l es o out ws hs)
    (ctx : Context l r) (full : l.mask = none) (mask : r.mask = (Slice.trim l names).mask) (keys : Equivalent r.entries (Slice.trim l names).entries) :
    ∃ next, r.link es o = .ok next ∧ Payloads (Slice.select names out) next := by
  let left := Slice.trim l names
  let kept := ws.filter (Slice.chosen names)
  let hosts := hs.filter (Slice.chosen names)
  have subset := Slice.project (names := names) old.toProduced full
  have need {row : Units.Row} (selected : Slice.chosen names row) : row.1.symbol ∈ names := by
    simpa [Slice.chosen,Slice.keep] using selected
  have selected : left.entries.mapM (buildWorker r o) = .ok kept := by
    apply same_map subset.workers
    rintro n m ⟨v,u⟩ present ready
    rw [Slice.worker] at ready
    obtain ⟨_,c⟩ := WorkerRecipe.built ready
    obtain ⟨seen,asked⟩ := List.mem_filter.mp present
    have selected := need asked
    have used := (old.contains (.inl seen)).2
    dsimp only at selected
    rw [c.symbol] at used selected
    have key := (List.mem_filter.mp m).1
    exact worker ready ctx (h.inputs _ _ selected used) (h.workers n selected key) (h.privatePlan n u selected used key)
      (h.tables _ _ selected used)
  obtain ⟨workers,local_,view⟩ := Slice.equivalent_rows keys selected
  have entries : r.hosts es = left.hosts es := by unfold Placement.hosts; rw [mask]
  have emitted : (r.hosts es).mapM (buildHost r o) = .ok hosts := by
    rw [entries]
    apply same_map subset.hosts
    rintro e m ⟨v,u⟩ present ready
    rw [Slice.host] at ready
    have c := HostRecipe.built ready
    obtain ⟨seen,asked⟩ := List.mem_filter.mp present
    have selected := need asked
    have used := (old.contains (.inr seen)).2
    dsimp only at selected
    rw [c.symbol] at used selected
    rw [Slice.hosts l full] at m
    have key := (List.mem_filter.mp m).1
    exact host ready ctx (h.inputs _ _ selected used) (h.hosts e u selected used key) (h.publicPlan e u selected used key)
      (h.tables _ _ selected used)
  have produced := Slice.remade subset view local_ emitted
  have rows : Equivalent (workers ++ hosts).reverse (kept ++ hosts).reverse := by
    intro x
    simp only [List.mem_reverse,List.mem_append,view x]
  refine ⟨_,Slice.produced produced,?_⟩
  rw [Slice.result_eq old,←Slice.result_selected]
  exact ⟨rows.map _,rows.map _⟩

end ViveProofs.Packages.Receipts
