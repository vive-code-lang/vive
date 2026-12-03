-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Physical.Local
import ViveProofs.Effects.Memo
import ViveProofs.Surface.Rewrite.Arrays

/-! Physical requests carry both source and immediate target names.
    Once the targets exist, the package pass and ordinary linker use
    the same memoized resolver and its finite-chain judgment. -/
namespace ViveProofs.Effects.Package.Physical
open Vive.Surface
open Vive.Surface.Package
open Forwarding
open Resolve (Declarations ForwardState collectForwards resolveRequest)
open ViveProofs.Surface.Rewrite (bind_ok)

abbrev Edge := String × String

def names (units : Units) := (requests units).map Prod.fst

def Targets (units : Units) (ds : Declarations) := ∀ edge ∈ requests units, edge.2 ∈ ds

private theorem resolve_iff : Forwarding.resolve contracts table st e = .ok out ↔
    e.2 ∈ table ∧ resolveRequest (.shared contracts) table st e.1 = .ok out := by
  unfold Forwarding.resolve
  by_cases hit : table.contains e.2 <;> simp [hit,Std.HashMap.mem_iff_contains]
  intro bad; cases bad

private theorem checked {edges : List Edge} : edges.foldlM (Forwarding.resolve contracts table) st = .ok out ↔
    (∀ edge ∈ edges, edge.2 ∈ table) ∧ (edges.map Prod.fst).foldlM (resolveRequest (.shared contracts) table) st = .ok out := by
  induction edges generalizing st with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.foldlM_cons,bind_ok,resolve_iff,ih,List.forall_mem_cons]
    constructor
    · rintro ⟨a,⟨target,done_⟩,targets,rest⟩
      exact ⟨⟨target,targets⟩,a,done_,rest⟩
    · rintro ⟨⟨target,targets⟩,a,done_,rest⟩
      exact ⟨a,⟨target,done_⟩,targets,rest⟩

theorem batch_iff : (requests inputs).foldlM (Forwarding.resolve contracts ds) {} = .ok st ↔
    Targets inputs ds ∧ collectForwards ds (names inputs) (.shared contracts) = .ok st := by
  unfold collectForwards names Targets
  rw [←Array.foldlM_toList,←Array.foldlM_toList,Array.toList_map,checked]
  simp only [Array.mem_toList]

structure Batch (s : Scope) (contracts : Std.HashMap String FunctionType) (inputs : Units) (table : Declarations) (st : ForwardState) (out : Units) : Prop where
  declarations : Forwarding.declarations inputs s = .ok table
  targets : Targets inputs table
  collected : collectForwards table (names inputs) (.shared contracts) = .ok st
  installed : out = inputs.map (install st)

theorem Batch.memo (run : Batch s contracts units table st out) : Forward.Valid (.shared contracts) table (names units) st := Forward.valid run.collected

theorem empty (none_ : requests units = #[]) : resolveForwards units s contracts = .ok units := by simp [resolveForwards,none_]; rfl

theorem nonempty_iff (has : requests units ≠ #[]) :
    resolveForwards units s contracts = .ok out ↔ ∃ table st, Batch s contracts units table st out := by
  have flag : (requests units).isEmpty = false := by simpa using has
  simp only [resolveForwards,flag,Bool.false_eq_true,↓reduceIte,pure_bind,bind_ok,batch_iff]
  constructor
  · rintro ⟨ds,tab,st,⟨seen,collect⟩,eq⟩
    exact ⟨ds,st,tab,seen,collect,(Except.ok.inj eq).symm⟩
  · rintro ⟨ds,st,tab,seen,collect,rfl⟩
    exact ⟨ds,tab,st,⟨seen,collect⟩,rfl⟩

def Resoluble (s : Scope) (contracts : Std.HashMap String FunctionType) (units : Units) :=
  requests units = #[] ∨ ∃ ds, Forwarding.declarations units s = .ok ds ∧ Targets units ds ∧
    ∀ n ∈ names units, ∃ fn, Forward.Resolves (.shared contracts) ds n fn

theorem possible_iff : (∃ out, resolveForwards units s contracts = .ok out) ↔ Resoluble s contracts units := by
  by_cases has : requests units = #[]
  · exact ⟨fun _ => .inl has,fun _ => ⟨units,empty has⟩⟩
  constructor
  · rintro ⟨out,read⟩
    obtain ⟨ds,st,batch⟩ := (nonempty_iff has).mp read
    exact .inr ⟨ds,batch.declarations,batch.targets,Forward.collect_iff.mp ⟨st,batch.collected⟩⟩
  · rintro (none_|⟨ds,loaded,seen,valid⟩)
    · contradiction
    obtain ⟨st,full⟩ := Forward.collect_iff.mpr valid
    exact ⟨_,(nonempty_iff has).mpr ⟨ds,st,loaded,seen,full,rfl⟩⟩

end ViveProofs.Effects.Package.Physical
