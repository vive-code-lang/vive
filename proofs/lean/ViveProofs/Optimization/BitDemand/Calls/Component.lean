-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Calls.Walk

namespace ViveProofs.Optimization.BitDemand.Calls
open Vive.Core
open Vive.Core.BitDemand.Calls

inductive Path (e : Edges) (roots : List String) : String → Prop where
  | start : n ∈ roots → Path e roots n
  | follow : Path e roots n → v ∈ next e n → Path e roots v

theorem Walk.retains (h : Walk e a todo out) : ∀ n ∈ a, n ∈ out := by
  induction h with
  | done => exact fun _ h => h
  | repeat_ _ _ ih => exact ih
  | expand _ _ ih => exact fun n m => ih n (Std.HashSet.mem_insert.mpr (.inr m))

theorem Walk.finds (h : Walk e a todo out) : ∀ n ∈ todo, n ∈ out := by
  induction h with
  | done => simp
  | repeat_ has then_ ih => exact List.forall_mem_cons.mpr ⟨then_.retains _ has,ih⟩
  | expand _ then_ ih =>
    exact List.forall_mem_cons.mpr ⟨then_.retains _ Std.HashSet.mem_insert_self,fun n m => ih n (List.mem_append_right _ m)⟩

theorem Walk.neighbors (h : Walk e a todo out) : ∀ n ∈ out, n ∉ a → ∀ v ∈ next e n, v ∈ out := by
  induction h with
  | done => exact fun _ yes no => (no yes).elim
  | repeat_ _ _ ih => exact ih
  | @expand _ x _ _ _ then_ ih =>
    intro n seen fresh v edge
    by_cases eq : x = n
    · cases eq
      exact then_.finds _ (List.mem_append_left _ edge)
    · exact ih n seen (by simp [eq,fresh]) v edge

theorem Walk.sound (h : Walk e a todo out) (old : ∀ x ∈ a, Path e roots x) (start : ∀ x ∈ todo, Path e roots x) :
    ∀ x ∈ out, Path e roots x := by
  induction h with
  | done => exact old
  | repeat_ _ _ ih => exact ih old (List.forall_mem_cons.mp start).2
  | expand _ _ ih =>
    obtain ⟨x,xs⟩ := List.forall_mem_cons.mp start
    apply ih
    · intro v hit
      rcases Std.HashSet.mem_insert.mp hit with eq|there
      · exact eq_of_beq eq ▸ x
      · exact old _ there
    · exact List.forall_mem_append.mpr ⟨fun _ h => x.follow h,xs⟩

abbrev region (e : Edges) (roots : List String) : Members := connected e {} roots

theorem connected_iff : n ∈ region e roots ↔ Path e roots n := by
  have trace := walk e {} roots
  constructor
  · exact trace.sound (by simp) (fun _ mem => .start mem) n
  · intro path
    induction path with
    | start m => exact trace.finds _ m
    | follow _ edge ih => exact trace.neighbors _ ih (by simp) _ edge

/-- Membership in the active set is exactly graph reachability from
a candidate containing a wide physical read. -/
theorem active_iff (g : Checked) (root : String) (wide : List CheckedProc) (n : String) :
    let net := network g root wide
    n ∈ net.active ↔ Path net.graph (starts net.workers wide) n := connected_iff

end ViveProofs.Optimization.BitDemand.Calls
