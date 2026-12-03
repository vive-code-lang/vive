-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Build
import Vive.Core.SSA.Coalescing

/-! Source positions through optimizer edits. A synthesized refusal
    can occupy a dead PC. An explicit fault or successful return has
    the identical instruction at that PC before the transformation. -/
namespace Vive.Core.Optimizer

inductive Explicit : Instr → Prop
  | fault : Explicit .fault
  | success : Explicit (.ret true)

structure SourcePC (before after_ : Array Instr) : Prop where
  width : after_.size = before.size
  original : ∀ {pc : Nat} {op}, Explicit op → after_[pc]? = some op → before[pc]? = some op

namespace SourcePC

theorem refl (x : Array Instr) : SourcePC x x := ⟨rfl,fun _ h => h⟩

theorem trans (h : SourcePC a b) (k : SourcePC b c) : SourcePC a c :=
  ⟨k.width.trans h.width,fun tag hit => h.original tag (k.original tag hit)⟩

theorem fault {pc : Nat} (h : SourcePC a b) (r : b[pc]? = some .fault) : a[pc]? = some .fault := h.original .fault r

theorem success {pc : Nat} (h : SourcePC a b) (r : b[pc]? = some (.ret true)) : a[pc]? = some (.ret true) :=
  h.original .success r

theorem edit (new_ : ¬Explicit op) : SourcePC code (code.set! i op) := by
  refine ⟨by simp,?_⟩
  intro pc ins kind hit
  rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds] at hit
  split at hit
  · split at hit <;> try contradiction
    cases Option.some.inj hit
    exact (new_ kind).elim
  exact hit

theorem jump : SourcePC code (code.set! i (.jump dst)) := edit (by intro h; cases h)

theorem refused : SourcePC code (code.set! i (.ret false)) := edit (by intro h; cases h)

theorem step : SourcePC code (code.set! i (.step op y n)) := edit (by intro h; cases h)

theorem map (same : ∀ i old, Explicit (f i old) → f i old = old) : SourcePC code (code.mapIdx f) := by
  refine ⟨by simp,?_⟩
  intro pc ins tag hit
  rw [Array.getElem?_mapIdx] at hit
  obtain ⟨old,found,rfl⟩ := Option.map_eq_some'.mp hit
  rwa [same pc old tag]

theorem built (name : Proc) code calls inputs : SourcePC code (SSA.build name code calls inputs).frame := by
  let out := (SSA.build name code calls inputs).frame
  have shape (pc : Nat) := SSA.build_reads name code calls inputs pc
  have empty (pc : Nat) : out.size ≤ pc ↔ code.size ≤ pc := by
    obtain ⟨_,eq⟩ := shape pc
    rw [←Array.getElem?_eq_none_iff,←Array.getElem?_eq_none_iff]
    rw [eq]; simp
  refine ⟨Nat.le_antisymm ((empty _).mpr (Nat.le_refl _)) ((empty _).mp (Nat.le_refl _)),?_⟩
  intro pc op tag hit
  obtain ⟨read,eq⟩ := shape pc
  rw [eq] at hit
  obtain ⟨ins,at_,rfl⟩ := Option.map_eq_some'.mp hit
  cases ins <;> first | exact at_ | cases tag

theorem allocated (p : CheckedProc) code inputs : SourcePC code (p.withCode code inputs).code := built ..

theorem loop' {xs : List α} {edit : (x : α) → x ∈ xs → σ → Id (ForInStep σ)}
    (view : σ → Array Instr)
    (safe : ∀ x mem s, SourcePC (view s) (view (edit x mem s).run.value)) :
    SourcePC (view init) (view (forIn' xs init edit).run) := by
  induction xs generalizing init with
  | nil => exact .refl _
  | cons x tail ih =>
    rw [List.forIn'_cons]
    have here := safe x (by simp) init
    cases h : edit x (by simp) init <;> rw [h] at here
    · exact here
    · exact here.trans (ih (fun a m => safe a (List.mem_cons_of_mem _ m)))

theorem loop {xs : List α} {edit : α → σ → Id (ForInStep σ)} (view : σ → Array Instr)
    (safe : ∀ x s, SourcePC (view s) (view (edit x s).run.value)) :
    SourcePC (view init) (view (forIn xs init edit).run) :=
  loop' (edit := fun x _ => edit x) view (fun x _ => safe x)


theorem gathered {xs : List α} {edit : (x : α) → x ∈ xs → σ → Id (ForInStep σ)}
    (view : σ → Array Instr) (run : forIn' xs init edit = result)
    (safe : ∀ x mem s, SourcePC (view s) (view (edit x mem s).run.value)) :
    SourcePC (view init) (view result) := by
  cases run
  exact loop' view safe

theorem coalesce (ok : SSA.coalesce q code = some out) : SourcePC code out := by
  unfold SSA.coalesce at ok
  dsimp only [Id.run,bind,pure,Id.instMonad] at ok
  split at ok <;> try contradiction
  simp only [Std.Range.forIn'_eq_forIn'_range'] at ok
  generalize scan : forIn' (m := Id) (_ : List Nat) _ _ = state at ok
  have old := gathered MProd.fst scan (by
    rintro i h ⟨rows,b⟩
    dsimp only
    repeat' first | exact .refl _ | exact jump | split)
  split at ok <;> try contradiction
  cases Option.some.inj ok
  apply old.trans
  apply loop' id
  intro i h s
  dsimp only
  repeat' first | exact .refl _ | exact jump | split

end SourcePC
end Vive.Core.Optimizer
