-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inlining.Frames
import ViveProofs.Text.Split

/-! The planner only selects names obtained by normalizing a physical target, regardless of unused declarations. -/
namespace ViveProofs.Cost.Inlining

open Vive Vive.Source Vive.Surface.Export Vive.Surface.Export.Inlining
open Worklist (weight)

private theorem takes (xs : List Char) : (xs.takeWhile (· != '<')).takeWhile (· != '<') = xs.takeWhile (· != '<') := by
  induction xs with
  | nil => rfl
  | cons c xs ih => by_cases h : c = '<' <;> simp [h,ih]

theorem normal (x : String) : Source.Targets.name (Source.Targets.name x) = Source.Targets.name x := by
  have eq (s : String) : Source.Targets.name s = String.mk (s.toList.takeWhile (· != '<')) :=
    Text.splitOn_head s '<'
  rw [eq,eq x]; exact congrArg String.mk (takes _)

theorem referred (use_ : n ∈ Source.Targets.names words) : Source.Targets.name n = n := by
  obtain ⟨index,_,got⟩ := List.mem_filterMap.mp use_
  change Option.map Source.Targets.name ((Source.statement words).2[index]?) = some n at got
  cases e : (Source.statement words).2[index]? <;> simp [e] at got
  rw [←got]
  exact normal _

theorem normalized (idx : Export.Indexed index) (child : y ∈ CallPlan.children index.physical x) :
    Source.Targets.name y = y := by
  have local_ := (List.mem_filter.mp child).1
  cases d : index.declarations[x]? with
  | none => simp [Std.HashMap.getD_eq_getD_getElem?,idx.edges,d] at local_
  | some row =>
    rw [Std.HashMap.getD_eq_getD_getElem?,idx.edges,d] at local_
    change y ∈ (callsOf row).toList at local_
    rw [Export.calls_of] at local_
    obtain ⟨_,_,name_⟩ := List.mem_flatMap.mp local_
    exact referred name_

theorem normal_candidate (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex)
    (choice : n ∈ Export.candidates i g m) : Source.Targets.name n = n := by
  obtain ⟨h,ne,_⟩ := (Export.candidates_iff p _ _).mp choice
  cases h with
  | root => contradiction
  | next _ edge => exact normalized idx edge

def Canonical (ctx : Context) := ∀ x ∈ ctx.selected, x ∈ ctx.declarations → Source.Targets.name x = x

theorem child_link (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex)
    (declared : ctx.declarations = g.decls) (ready : Canonical ctx)
    (mem : n ∈ g.physical.order.toList) (here : ctx.declarations[n]? = some d)
    (ref_ : y ∈ Export.calls d.body.toList) (use_ : y ∈ ctx.selected) (hit : y ∈ ctx.declarations) :
    y ∈ CallPlan.children (Export.physicalCalls i) n := by
  have norm := ready y use_ hit
  rw [declared,p.decls] at hit here
  exact idx.link norm (p.reached idx mem) hit (by rw [read_decl here]; exact ref_)

theorem child_mem (p : Export.Prepared i g) (mem : n ∈ g.physical.order.toList)
    (edge : y ∈ CallPlan.children (Export.physicalCalls i) n) : y ∈ g.physical.order.toList := by
  rw [p.physical,CallPlan.reachable] at mem ⊢
  exact mem.next edge

def descendants (ctx : Context) (counts : String → Nat) n := if ctx.selected.contains n then counts n else 0

theorem billed (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex)
    (declared : ctx.declarations = g.decls) (ready : Canonical ctx)
    (small : Export.Small (Export.physicalCalls i) i.entry)
    (mem : n ∈ g.physical.order.toList) (here : g.decls[n]? = some d) :
    let count := frames (Export.physicalCalls i) i.entry
    weight (descendants ctx count) (Export.calls d.body.toList) + 1 ≤ count n := by
  refine covered_frames p idx small _ (fun x=>?_) (fun x nz has=>?_) mem here
  · unfold descendants; split <;> omega
  have take_ : ctx.selected.contains x := by
    by_cases h : ctx.selected.contains x
    · exact h
    simp [descendants,h] at nz
  exact ready x (Std.HashSet.mem_iff_contains.mpr take_) (by rw [declared,p.decls]; exact has)

end ViveProofs.Cost.Inlining
