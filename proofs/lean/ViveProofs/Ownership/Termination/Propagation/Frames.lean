-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Propagation.Facts

/-!
# Partial facts at a call boundary

Actual arguments are projected in their declared order.
The saved caller vacates the transferred positions, and a
normal return restores each through its positional mapping.
The relation permits duplicate and missing positions using
the same reads and writes as the reference machine.
-/
namespace ViveProofs.Ownership.Termination.Propagation
open Vive.Core Reference

variable {s : Store} {t : Slots}

def arguments (s : Store) (xs : List Nat) : Store := (xs.map fun i => s[i]!).toArray

theorem Fits.arguments (fit : Fits s t) (xs : List Nat) : Fits (Propagation.arguments s xs) ((xs.map (t[·]!)).toArray) := by
  apply of_each (by simp [Propagation.arguments])
  intro j h
  have bound : j < xs.length := by simpa [Propagation.arguments] using h
  simpa [Propagation.arguments,getElem!_def,bound] using fit.at_ xs[j]

def localFact (slot : Slot) :=
  match slot.byteSource with
  | some (.literal l) => Fact.group (.bytes l.data.size) #[]
  | some (.input _) => .any
  | none => .vacant

private theorem localOk (slot : Slot) (t : Slots) :
    Holds (localFact slot) ((slot.byteSource.bind (Reference.initialView t)).map Value.byteView) := by
  simp only [localFact]
  cases slot.byteSource
  · exact .vacant
  rename_i b
  cases b
  · exact (Fits.unknown #[]).group rfl
  · exact .any

def initial (q : CheckedProc) (s : Store) := s ++ q.decl.locals.toArray.map localFact

theorem Fits.initial (fit : Fits s t) (q : CheckedProc) : Fits (Propagation.initial q s) (entrySlots q t) := by
  apply fit.append
  change Fits (q.decl.locals.toArray.map localFact) (q.decl.locals.toArray.map (fun slot => (slot.byteSource.bind (Reference.initialView t)).map Value.byteView))
  apply of_each (by simp)
  intro i h
  have valid : i < q.decl.locals.length := by simpa using h
  simpa [getElem!_def,valid] using localOk q.decl.locals[i] t

def vacate (s : Store) (xs : List Nat) := xs.foldl (fun p i => p.set! i .vacant) s

theorem Fits.vacate (h : Fits s t) (xs : List Nat) : Fits (Propagation.vacate s xs) (moveArgs t xs) := by
  induction xs generalizing s t with
  | nil => exact h
  | cons i rest ih => exact ih (h.set .vacant i)

def recovered (s : Store) (xs : List Nat) (out : Store) :=
  xs.zipIdx.foldl (fun (p : Store) (i,j) => p.set! i out[j]!) (vacate s xs)

private theorem restore (h : Fits s t) (ok : Fits out result) (xs : List (Nat × Nat)) :
    Fits (xs.foldl (fun (p : Store) (i,j) => p.set! i out[j]!) s)
      (xs.foldl (fun (p : Slots) (i,j) => p.set! i result[j]!) t) := by
  induction xs generalizing s t with
  | nil => exact h
  | cons x rest ih => exact ih (h.set (ok.at_ x.2) x.1)

theorem Fits.recovered (h : Fits s t) (xs : List Nat) (ok : Fits out result) :
    Fits (Propagation.recovered s xs out) (restoreArgs (moveArgs t xs) xs result) :=
  restore (h.vacate xs) ok xs.zipIdx

end ViveProofs.Ownership.Termination.Propagation
