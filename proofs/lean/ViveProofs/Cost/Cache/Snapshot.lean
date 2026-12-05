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
abbrev Saved := Vive.Compiler.Package.Saved
def savedRows old terms records := (Vive.Compiler.Package.MemoSnapshot.mk old terms).openRows records

structure Payload where
  unwind : Array (List Nat)
  occupied : Array Nat
  forgets : List (Nat × Ty)

def payload (p : CheckedProc) : Payload := ⟨p.unwind,p.occupied,p.implicitForgets⟩

def retained (old : Previous) : Payload := ⟨old.unwind,old.occupied,old.forgets⟩

def canonical (q : CheckedProc) : CheckedProc :=
  {q with cleanup := .explicit q.unwind,occupancy := q.occupied.map Occupancy.narrow}

/-- Exposing the cache representation preserves the entire typed frame. -/
@[simp] theorem canonical_eq (q : CheckedProc) : canonical q = q := by
  unfold canonical CheckedProc.unwind CheckedProc.occupied
  rw [Cleanup.explicit_rows,Occupancy.unpacked]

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

theorem recreated (ready : Source c b q) : recreate c b (payload q) = q := by
  conv => rhs; rw [←canonical_eq q]
  unfold recreate canonical payload
  simp only [CheckedProc.ofCode,CheckedProc.ofFrame,ready.decl,ready.graph,ready.raw]

private theorem declaration (c : Bodies) (b : Body) : (key c b).decl = b.decl ∧ (key c b).code = b.code := ⟨rfl,rfl⟩

theorem restore_source (hit : restored c (packageMemo identity saved f) b = some q) :
    ∃ old, saved.frames[b.decl.name]? = some old ∧ q = recreate c b (retained old) := by
  unfold restored packageMemo at hit
  obtain ⟨old,found,hit⟩ := Option.bind_eq_some.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some.mp hit
  rw [(declaration c b).1] at found
  cases Option.some.inj hit
  exact ⟨old,found,rfl⟩

/-- Reuse against the same pre-refinement frame data. The previous
    signature table and allocated code are unnecessary for replay. -/
theorem restore_eq (hit : restored c (packageMemo identity saved f) b = some cached)
    (prior : saved.frames[b.decl.name]? = some old) (done : c.admit b (c.plan b) = .ok fresh)
    (same : retained old = payload fresh) : cached = fresh := by
  obtain ⟨old',found,rfl⟩ := restore_source (identity := identity) (f := f) hit
  cases Option.some.inj (found.symm.trans prior)
  rw [same,recreated (source done)]

end ViveProofs.Cost.Cache
