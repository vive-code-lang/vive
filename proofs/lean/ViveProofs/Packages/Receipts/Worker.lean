-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Receipts.Inputs

/-! Exact replay of a native worker from local receipts and
    conventions even when its surrounding graph changes. -/
namespace ViveProofs.Packages.Receipts
open Vive.Core Vive.Compiler.Package Vive.Analysis.Reachable

structure Policy (l r : Placement) (root : String) : Prop where
  frames : l.framesFor root = r.framesFor root
  fresh : l.convention.fresh root = r.convention.fresh root
  flags : l.convention.flags.getD root 0 = r.convention.flags.getD root 0
  runtime : l.convention.runtime root = r.convention.runtime root

variable {l r : Placement} {o : RecipeOptions} {u : UnitReads} {root : String} {v : Recipe}

private def gather (l : Placement) (o : RecipeOptions) (root : String) :=
  l.gather o (WorkerRecipe.copies l o root) (WorkerRecipe.examined l o root) root

private theorem contents (ok : gather l o root = .ok rows) (cert : WorkerRecipe.Certificate l o root v u order)
    (context : Context l r) (inputs : Inputs l r u) (op : Optimization l r o root u) : gather r o root = .ok rows := by
  have reads : WorkerRecipe.examined l o root = WorkerRecipe.examined r o root := op.inspected
  obtain ⟨_,_,paths,_⟩ := Contents.gathered ok
  unfold gather Placement.gather
  rw [←reads]
  exact foldFromRoots_replay ok fun n hit => (inspected cert ((paths _).mp hit) context inputs op).symm

theorem root_read (original : buildWorker l o root = .ok (v,u)) : root ∈ u.bodies := by
  obtain ⟨_,cert⟩ := WorkerRecipe.built original
  rcases needed cert (.root : WorkerRecipe.Needed l o root root) with ⟨cut,_⟩|⟨_,seen⟩
  · exact (cut.1 rfl).elim
  · exact seen

theorem worker (original : buildWorker l o root = .ok (v,u)) (context : Context l r) (inputs : Inputs l r u)
    (policy : Policy l r root) (op : Optimization l r o root u) : buildWorker r o root = .ok (v,u) := by
  obtain ⟨_,cert⟩ := WorkerRecipe.built original
  obtain ⟨rows,hit,_⟩ := Result.bind_ok original
  change gather l o root = .ok rows at hit
  have next := contents hit cert context inputs op
  obtain ⟨_,_,seen,_⟩ := Contents.gathered hit
  have rowsEq := residents (f := rows.members.contains) inputs.residents (fun n coll => by
    have selected := (seen n).mp (Std.HashSet.mem_iff_contains.mpr coll)
    rcases needed cert selected with ⟨_,got⟩|⟨_,got⟩
    · exact keys_read (.inr got)
    · exact keys_read (.inl got))
  unfold gather WorkerRecipe.copies WorkerRecipe.examined at hit next
  have prices : (l.copies o.optimize root).2.prices = (r.copies o.optimize root).2.prices := congrArg ImportReads.prices op.inspected
  have decl : l.workers.byName[root]!.decl = r.workers.byName[root]!.decl :=
    congrArg Body.decl (inputs.bodies root (root_read original))
  have links (calls : List String) :
      (if o.optimize then l.sourceLinks o.separate root calls else (none,[])) =
      (if o.optimize then r.sourceLinks o.separate root calls else (none,[])) := by
    split
    · rw [op.links (by assumption)]
    · rfl
  rw [←original]
  unfold buildWorker
  dsimp only
  simp only [hit,next,prices,links,context.includes,context.records,rowsEq,bind,Except.bind,policy.frames,policy.fresh,policy.flags,policy.runtime,decl]

/-- In an unoptimized link, the returned unit receipt supplies the
    only worker names at which a declaration or boundary must agree. -/
theorem plain (original : buildWorker l o root = .ok (v,u)) (off : o.optimize = false)
    (context : Context l r) (inputs : Inputs l r u) (policy : Policy l r root) : buildWorker r o root = .ok (v,u) :=
  worker original context inputs policy (Optimization.plain off)

end ViveProofs.Packages.Receipts
