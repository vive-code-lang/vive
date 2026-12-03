-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Publication
import ViveProofs.Diagnostics.Cache

/-! A saved package row stores explicit cleanup lists and integer
    occupancy masks. The restore reader rebuilds its graph with the
    current source declaration, resolved code and signature table. -/
namespace ViveProofs.Cost.Cache

open Vive.Core Admission
open Vive.Compiler.Package (Previous packageMemo)
open Diagnostics.Cache (key restored obtainProc)

abbrev Refine := CheckedProc → Std.HashSet String → Result CheckedProc
abbrev Saved := Std.HashMap String Previous

structure Payload where
  unwind : Array (List Nat)
  occupied : Array Nat
  forgets : List (Nat × Ty)

def payload (p : CheckedProc) : Payload := ⟨p.unwind,p.occupied,p.implicitForgets⟩

def retained (old : Previous) : Payload := ⟨old.unwind,old.occupied,old.forgets⟩

def canonical (q : CheckedProc) : CheckedProc :=
  {q with cleanup := .explicit q.unwind,occupancy := q.occupied.map Occupancy.narrow}

private theorem masks (xs : Array Nat) : (xs.map Occupancy.narrow).map Occupancy.mask = xs := by
  rw [Array.map_map]
  exact Array.map_id xs

@[simp] theorem saved_payload (q : CheckedProc) : payload (canonical q) = payload q := by
  unfold payload
  have eq : (canonical q).occupied = q.occupied := masks _
  rw [eq]
  rfl

@[simp] theorem twice (q : CheckedProc) : canonical (canonical q) = canonical q := by
  have eq : (canonical q).occupied = q.occupied := masks _
  unfold canonical at eq
  unfold canonical
  rw [eq]
  rfl

@[simp] theorem packed (q : CheckedProc) :
    Vive.Compiler.Package.Body.pack (canonical q) = Vive.Compiler.Package.Body.pack q := by
  have eq : (canonical q).occupied = q.occupied := masks _
  unfold Vive.Compiler.Package.Body.pack
  rw [eq]
  rfl

theorem unwind_at (q : CheckedProc) (pc : Nat) : (canonical q).unwindAt? pc = q.unwindAt? pc :=
  Packages.Image.unwind_at q q.graph.calls pc

theorem occupied_at (q : CheckedProc) (pc slot : Nat) : (canonical q).occupiedAt pc slot = q.occupiedAt pc slot :=
  Packages.Image.occupied_at q q.graph.calls pc slot

/-- Equal canonical values have the same entire SSA graph, per-site
    release order and per-slot occupancy, including wide frames. -/
structure Observations (q p : CheckedProc) : Prop where
  graph : p.graph = q.graph
  image : Vive.Compiler.Package.Body.pack p = Vive.Compiler.Package.Body.pack q
  cleanup : ∀ pc, p.unwindAt? pc = q.unwindAt? pc
  occupied : ∀ pc slot, p.occupiedAt pc slot = q.occupiedAt pc slot

theorem observations (eq : canonical p = canonical q) : Observations q p := by
  have g := congrArg CheckedProc.graph eq
  refine ⟨g,?_,?_,?_⟩
  · rw [←packed p,eq,packed]
  · intro pc; rw [←unwind_at p,eq,unwind_at]
  · intro pc i; rw [←occupied_at p,eq,occupied_at]

structure Source (c : Bodies) (b : Body) (q : CheckedProc) : Prop where
  decl : q.decl = b.decl
  graph : q.graph = SSA.build b.decl b.code c.signatures
  raw : q.excludesExplicitFault = false

theorem source (done : c.admit b plan = .ok q) : Source c b q := by
  unfold Bodies.admit at done
  split at done
  · cases Except.ok.inj done
    exact ⟨rfl,rfl,rfl⟩
  simp only [pure_bind] at done
  obtain ⟨⟨_,_,_⟩,_,done⟩ := Result.bind_ok done
  cases Except.ok.inj done
  exact ⟨rfl,rfl,rfl⟩

def recreate (c : Bodies) (b : Body) (data : Payload) :=
  {CheckedProc.ofCode b.decl b.code data.unwind data.occupied c.signatures with implicitForgets := data.forgets}

theorem recreated (ready : Source c b q) : recreate c b (payload q) = canonical q := by
  unfold recreate canonical payload
  simp only [CheckedProc.ofCode,CheckedProc.ofFrame,ready.decl,ready.graph,ready.raw]

private theorem declaration (c : Bodies) (b : Body) : (key c b).decl = b.decl ∧ (key c b).code = b.code := ⟨rfl,rfl⟩

theorem restore_source (hit : restored c (packageMemo identity saved f) b = some q) :
    ∃ old, saved[b.decl.name]? = some old ∧ q = recreate c b (retained old) := by
  unfold restored packageMemo at hit
  obtain ⟨old,found,hit⟩ := Option.bind_eq_some.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some.mp hit
  rw [(declaration c b).1] at found
  cases Option.some.inj hit
  exact ⟨old,found,rfl⟩

/-- Reuse against the same pre-refinement frame data. The previous
    signature table and allocated code are unnecessary for replay. -/
theorem restore_eq (hit : restored c (packageMemo identity saved f) b = some cached)
    (prior : saved[b.decl.name]? = some old) (done : c.admit b (c.plan b) = .ok fresh)
    (same : retained old = payload fresh) : cached = canonical fresh := by
  obtain ⟨old',found,rfl⟩ := restore_source (identity := identity) (f := f) hit
  cases Option.some.inj (found.symm.trans prior)
  rw [same,recreated (source done)]

end ViveProofs.Cost.Cache
