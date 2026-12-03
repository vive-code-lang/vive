-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower

/-! Equality of the graphs used by the batched, single-entry and
    single-export readers, including the order of specialized names. -/
namespace ViveProofs.Surface.RootSelection
open Vive.Core KeyLower

private theorem lookup (f : CheckedProc → α) (p : Checked) (n : String) :
    (p.procs.foldr (fun q (m : Std.HashMap String α) => m.insert q.decl.name (f q)) {})[n]? =
      (p.findProc? n).map f := by
  rw [Checked.findProc?_eq]
  induction p.procs with
  | nil => simp
  | cons q qs ih =>
    by_cases h : q.decl.name = n <;> simp [Std.HashMap.getElem?_insert, h, ih]

private theorem reuse_congr (p : Checked) (u v : CheckedProc → Bool)
    (agree : ∀ n q, p.procedure n = .ok q → u q = v q) (all : List ProcInstance) :
    sourceGraphWith p p.procedure u all = sourceGraphWith p p.procedure v all := by
  unfold sourceGraphWith
  dsimp only
  congr 2
  funext inst state
  split
  · rfl
  · cases h : p.procedure inst.name with
    | error _ => rfl
    | ok q => simp only [pure, Except.pure, bind, Except.bind, agree _ _ h]

private theorem found {p : Checked} (h : p.procedure n = .ok q) : p.findProc? q.decl.name = some q := by
  cases d : p.findProc? n with
  | none => rw [Checked.procedure, d] at h; cases h
  | some r =>
    simp only [Checked.procedure, d, Option.elim_some, Except.ok.injEq] at h
    subst r
    have eq : q.decl.name = n := by
      rw [Checked.findProc?_eq] at d
      simpa using List.find?_some d
    rw [eq, d]

private theorem cached_reuse (f : CheckedProc → α) (g : α → Bool) (p : Checked) (all : List ProcInstance) :
    sourceGraphWith p p.procedure (fun q => ((p.findProc? q.decl.name).map f).any g) all =
      sourceGraphWith p p.procedure (fun q => g (f q)) all :=
  reuse_congr p _ _ (fun _ _ h => by rw [found h]; rfl) all

private theorem cached_bind (p : Checked) (n : String) (f : CheckedProc → α) (g : α → Result β) :
    (((p.findProc? n).map f).elim (.error s!"unknown procedure '{n}'") .ok >>= g) =
      (p.procedure n >>= fun q => g (f q)) := by
  unfold Checked.procedure
  cases p.findProc? n <;> rfl

private theorem map_bind (r : Result α) (f : α → β) :
    r.map f = r >>= fun x => pure (f x) := by
  cases r <;> rfl

private theorem instances (p : Checked) (roots : List ProcInstance) :
    p.instancesFrom roots = ProcInstance.reachableFromRoots roots (fun inst => do
      let q ← p.procedure inst.name
      p.selectCallees (← q.calleesAt inst.types)) := by
  unfold Checked.instancesFrom Checked.indexedCallees
  dsimp only
  congr 1
  funext inst
  have idx := lookup id p inst.name
  change p.proceduresByName[inst.name]? = _ at idx
  simp only [Option.map_id] at idx
  rw [idx, Checked.procedure]
  cases p.findProc? inst.name <;> rfl

private theorem callee (p : Checked) (q : CheckedProc) (ts : List Ty) :
    (if ts.isEmpty then (q.calleesAt [] >>= p.selectCallees) else (q.calleesAt ts >>= p.selectCallees)) =
      (q.calleesAt ts >>= p.selectCallees) := by
  cases ts <;> rfl

/-- Batched selection and one ordinary selection return the same graph and
    specialization names in discovery order, with identical diagnostics.
    This includes generic callees and the fallback through rechecking. -/
theorem cached_eq (p : Checked) : p.prepareRoots = p.reachableNamed := by
  funext root
  unfold Checked.prepareRoots Checked.rootReader Checked.reachableNamed
  dsimp only
  simp only [lookup, cached_bind, Thunk.get, callee, ← instances, map_bind, bind_pure, cached_reuse]
  unfold concreteInstances Checked.reachableInstances sourceGraph?
  rw [bind_assoc]
  congr 1
  funext q
  split <;> rfl

/-- The shared batch reader has the same selection function. -/
theorem reader_eq (p : Checked) : p.rootReader = ⟨p.reachableNamed⟩ :=
  congrArg RootReader.mk (cached_eq p)

/-- Linking a single export accepts the same roots and returns the same
    graph and instance names. The linker's generic-root error names the export. -/
theorem singleton_eq (p : Checked) (name : String) :
    (p.specializeRoots [name]).toOption = (p.reachableNamed name).toOption := by
  unfold Checked.specializeRoots Checked.reachableNamed concreteInstances Checked.reachableInstances
  dsimp only
  simp only [List.forIn_cons, List.forIn_nil, List.map_cons, List.map_nil]
  cases p.procedure name with
  | error reason => rfl
  | ok q =>
    simp only [bind, Except.bind, pure, Except.pure]
    cases q.decl.params.isEmpty <;> rfl

theorem singleton_iff (p : Checked) (root : String) :
    p.specializeRoots [root] = .ok selected ↔ p.reachableNamed root = .ok selected := by
  have eq := singleton_eq p root
  cases a : p.specializeRoots [root] <;> cases b : p.reachableNamed root <;> simp_all [Except.toOption]

end ViveProofs.Surface.RootSelection
