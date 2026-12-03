-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Prefix.Route
import Vive.Compiler.Correspondence.Tasks.Partition

namespace Vive.Compiler.Correspondence.Tasks.Prefix
open Core Reference

open Partition (Interval Tiles threshold Job)

def Term.nat (v : Values) (t : Term) := (t.get v).toNat

def Test.interval (v : Values) (t : Test) : Interval := ⟨t.lower.nat v,t.upper.nat v⟩

def Test.pivot (forward : Bool) (t : Test) := if forward then Term.sub t.upper t.lower else t.lower

theorem Test.pivot_get {t : Test} (order : t.order v) : (t.pivot dir).get v = (threshold dir (t.interval v)).toUInt64 := by
  cases dir
  · simp [pivot,threshold,interval,Term.nat]
  · unfold Test.order at order
    simpa [pivot,threshold,interval,Term.nat,Term.get] using Library.word_sub order

/-- The target and editable range of one authored call. -/
structure Demand where
  target : Job
  window : Test
  captures : List (Option Term)
  outputs : List String
  deriving DecidableEq

/-- Direct windows on one public input. The extent and each cut
    refer to lexical bindings in the checked parent. -/
structure Plan where
  name : String
  args : List String
  inputs : Nat
  root : Nat
  domains : List Test
  dir : Bool
  children : List Demand
  foreground : Option Demand

def windows (xs : List Demand) (fore : Option Demand) : List Test :=
  (xs ++ fore.toList).map (·.window)

def Plan.guards (s : Plan) : List Test :=
  s.domains ++ (windows s.children s.foreground).flatMap fun t => [t,⟨t.upper,.extent⟩]

def Plan.fits (s : Plan) (v : Values) := s.guards.all (Test.holds v)

theorem Plan.fits_iff (s : Plan) : s.fits v ↔ (∀ t ∈ s.domains, Test.order v t) ∧
    (∀ t ∈ windows s.children s.foreground, t.order v ∧ t.upper.nat v ≤ Term.extent.nat v) := by
  simp only [fits,guards,List.all_append,Bool.and_eq_true,List.all_eq_true,Test.holds_iff,
    List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨h,f⟩
    exact ⟨h,fun t ht => ⟨f t ⟨t,ht,.inl rfl⟩,f _ ⟨t,ht,.inr rfl⟩⟩⟩
  · rintro ⟨h,f⟩
    refine ⟨h,?_⟩
    rintro _ ⟨t,ht,rfl | rfl⟩
    · exact (f _ ht).1
    · exact (f t ht).2

abbrev targets (xs : List Demand) := xs.map (·.target)
abbrev finalJob (x : Option Demand) := x.map (·.target)
abbrev ranges (v : Values) (xs : List Demand) := xs.map (fun x => x.window.interval v)
abbrev remaining (v : Values) (x : Option Demand) := x.map (fun w => w.window.interval v)

def Plan.workers (s : Plan) := s.children ++ s.foreground.toList

/-- Preserve each scalar capture at the worker slot with the same
    position in the call's physical input frame. -/
def Plan.captured (s : Plan) (v : Values) (task : Scheduler.Task) : Prop :=
  ∀ (i : Fin s.workers.length) (j : Fin s.workers[i.val].captures.length) (x : Term),
    s.workers[i.val].captures[j.val] = some x →
      ∃ a, Partition.leaf task i.val = some a ∧ a.frame.slots[j.val]? = some (Library.word (x.get v))

def Plan.issued (s : Plan) (v : Values) (task : Scheduler.Task) :=
  Partition.Issued v.base (targets s.children) (finalJob s.foreground) (ranges v s.children)
    (remaining v s.foreground) task ∧ s.captured v task

/-- Identical endpoints connect successive lexical windows. -/
def linked (dir : Bool) (lo hi : Term) : List Demand → Option Demand → Bool
  | [],none => decide (lo = hi)
  | [],some d => decide (d.window = ⟨lo,hi⟩)
  | d::ds,fg => if dir then decide (d.window.lower = lo) && linked dir d.window.upper hi ds fg
      else decide (d.window.upper = hi) && linked dir lo d.window.lower ds fg

theorem tiled (h : linked dir lo hi xs fg = true) (fit : ∀ t ∈ windows xs fg, t.order v) :
    Tiles dir (lo.nat v) (hi.nat v) (ranges v xs) (remaining v fg) := by
  induction xs generalizing lo hi with
  | nil =>
    cases fg with
    | none =>
      simp [linked] at h
      cases h
      exact .idle
    | some d =>
      simp [linked] at h
      change Tiles dir _ _ [] (some (d.window.interval v))
      have order := fit d.window (by simp [windows])
      rw [h] at order ⊢
      exact .front order
  | cons d ds ih =>
    have order := fit d.window (by simp [windows])
    have rest : ∀ t ∈ windows ds fg, t.order v := fun t ht => fit t (List.mem_cons_of_mem _ ht)
    cases dir <;> simp [linked] at h
    · cases h.1
      exact .descending order (ih h.2 rest)
    · cases h.1
      exact .ascending order (ih h.2 rest)

theorem Plan.tiles {s : Plan} {v : Values} (h : linked s.dir (.literal 0) .extent s.children s.foreground)
    (bound : v.base.length < UInt64.size) (fits : s.fits v) :
    Tiles s.dir 0 v.base.length (ranges v s.children) (remaining v s.foreground) := by
  have result := tiled h (fun t ht => ((s.fits_iff.mp fits).2 t ht).1)
  simpa [Term.nat,Term.get,UInt64.toNat_ofNat_of_lt' bound] using result

end Vive.Compiler.Correspondence.Tasks.Prefix
