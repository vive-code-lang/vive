-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Whole

namespace Vive.Compiler.Correspondence.Iteration
open Core Reference
variable {catalog : Catalog} {v : Selection.Validation src linked graph named root}

/-- One count per selected worker, in the order of the whole-program
    certificate. Plain Core workers have count zero. -/
inductive Inventory (catalog : Catalog) (v : Selection.Validation src linked graph named root) :
    List (Whole.Member catalog v) → List Nat → Prop where
  | nil : Inventory catalog v [] []
  | cons (worker : Covered v.context graph m.actual m.authored n)
      (others : Inventory catalog v ms ns) : Inventory catalog v (m::ms) (n::ns)

abbrev SummaryTable (cert : Whole.Certificate catalog v) :=
  {counts : List Nat // Inventory catalog v cert.members counts}

private def collect : (ms : List (Whole.Member catalog v)) →
    Result {ns : List Nat // Inventory catalog v ms ns}
  | [] => .ok ⟨[],.nil⟩
  | m::ms => do
    let ⟨n,checked⟩ ← m.ranges.mapError (fun e => s!"{m.actual.decl.sourceName}: {e}")
    let rest ← collect ms
    return ⟨n::rest.val,.cons checked rest.property⟩

def inventory (cert : Whole.Certificate catalog v) : Result (SummaryTable cert) :=
  collect cert.members

theorem Inventory.member (h : Inventory catalog v ms ns) (inside : m ∈ ms) :
    ∃ n ∈ ns, Covered v.context graph m.actual m.authored n := by
  induction h with
  | nil => simp at inside
  | cons first rest ih =>
    cases List.mem_cons.mp inside with
    | inl hit => cases hit; exact ⟨_,List.mem_cons_self ..,first⟩
    | inr later => obtain ⟨n,hit,ok⟩ := ih later; exact ⟨n,List.mem_cons_of_mem _ hit,ok⟩

theorem Inventory.count (h : Inventory catalog v ms ns) (inside : n ∈ ns) :
    ∃ m ∈ ms, Covered v.context graph m.actual m.authored n := by
  induction h with
  | nil => simp at inside
  | cons first rest ih =>
    cases List.mem_cons.mp inside with
    | inl hit => cases hit; exact ⟨_,List.mem_cons_self ..,first⟩
    | inr later => obtain ⟨m,hit,ok⟩ := ih later; exact ⟨m,List.mem_cons_of_mem _ hit,ok⟩

/-- A positive site count identifies a typed command schedule with that
    many recorded ranges. All of them have the order and exhaustion proof
    for the selected worker. -/
theorem Covered.schedule (h : Covered ctx graph proc authored n) (positive : 0 < n) :
    ∃ p : Frame.Order.Program, p.graph = graph ∧ p.context = ctx ∧
      Frame.Order.Valid p proc ∧ p.script.counts.length = n ∧
      ∀ loop ∈ p.script.counts, CheckedRange p proc.decl.slots.length loop := by
  cases authored with
  | none => cases h; contradiction
  | some form =>
    cases form with
    | framed s =>
      obtain ⟨t,sites,ok⟩ := h
      exact ⟨t.source,rfl,rfl,t.ordered,sites.symm,ok⟩
    | value s =>
      obtain ⟨t,sites,ok⟩ := h
      exact ⟨t.checked.source,rfl,rfl,t.checked.ordered,sites.symm,ok⟩

end Vive.Compiler.Correspondence.Iteration
