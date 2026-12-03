-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Traversal.Stores.Segment

/-! Align stores from overlapping time intervals of the same recording.
    Entries line up at the original event positions, even when a worker
    starts inside an already running traversal or a path is reused. -/
namespace ViveProofs.Traversal.Stores
open Vive.Core Reference Interleaving
open Vive.Compiler.Correspondence.Scheduling
open ViveProofs.Concurrency.Routing
open Scheduler (Task World)
open Vive.Runtime.Service (RunOptions)
open Vive.Memory (Interleave)

def owner : Action → List Bool
  | .inside .left a => false :: owner a
  | .inside .right a => true :: owner a
  | _ => []

def actual (e : Event Memory) := reported (owner e.action) e

private theorem labeled (h : label path a = some (.op name op)) : owner a = path := by
  induction path generalizing a with
  | nil => cases h; rfl
  | cons side tail ih =>
    cases a <;> try (cases side <;> contradiction)
    rename_i dir inner
    cases dir <;> cases side <;> try contradiction
    all_goals simp only [owner,ih h]

private theorem recognized (h : sample act w m = some x) : ∃ name op, act = some (.op name op) := by
  cases act <;> try contradiction
  rename_i a
  cases a <;> try contradiction
  exact ⟨_,_,rfl⟩

theorem reported_owner (h : reported path e = some x) : owner e.action = path := by
  unfold reported at h
  cases result : e.after <;> simp only [result,Except.toOption,bind,Option.bind] at h
  · contradiction
  rename_i pair
  obtain ⟨_,_⟩ := pair
  obtain ⟨_,_,hit⟩ := recognized h
  exact labeled hit

abbrev Tape := List (Option Write)
def decode : Tape → List Write := List.filterMap id
def erase (xs : Tape) : Tape := xs.map fun _ => none
def merge (xs ys : Tape) : Tape := List.zipWith (fun x y => x.orElse fun _ => y) xs ys

/-- Every selected entry is an actual store at precisely this position.
    Empty entries record the timestamps excluded by the selection. -/
inductive Selection : Tape → Tape → Prop where
  | nil : Selection [] []
  | skip (tail : Selection xs ys) : Selection (x::xs) (none::ys)
  | hit (tail : Selection xs ys) : Selection (some x::xs) (some x::ys)

theorem Selection.append (a : Selection xs ys) (b : Selection us vs) : Selection (xs++us) (ys++vs) := by
  induction a with
  | nil => exact b
  | skip _ ih => exact .skip ih
  | hit _ ih => exact .hit ih

theorem Selection.blank : Selection xs (erase xs) := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .skip ih

theorem Selection.branch {events : List (Event Memory)} : Selection (events.map actual) (events.map (reported path)) := by
  induction events with
  | nil => exact .nil
  | cons e _ ih =>
    simp only [List.map_cons]
    cases h : reported path e
    · exact .skip ih
    · rw [actual,reported_owner h,h]
      exact .hit ih

theorem Selection.sublist (h : Selection full picked) : (decode picked).Sublist (decode full) := by
  induction h with
  | nil => exact .slnil
  | @skip _ _ x _ ih =>
    cases x
    · exact ih
    · exact ih.cons _
  | hit _ ih => exact ih.cons₂ _

theorem Selection.combine (a : Selection all xs) (b : Selection all ys)
    (apart : ∀ x ∈ decode xs, x ∉ decode ys) :
    Selection all (merge xs ys) ∧ Interleave (decode xs) (decode ys) (decode (merge xs ys)) := by
  induction a generalizing ys with
  | nil => cases b; exact ⟨.nil,.nil⟩
  | skip _ ih =>
    cases b with
    | skip rest => obtain ⟨ok,perm⟩ := ih rest apart; exact ⟨.skip ok,perm⟩
    | hit rest =>
      obtain ⟨ok,perm⟩ := ih rest (fun x h g => apart x h (List.mem_cons_of_mem _ g))
      exact ⟨.hit ok,.right perm⟩
  | hit _ ih =>
    cases b with
    | skip rest =>
      obtain ⟨ok,perm⟩ := ih rest (fun x h => apart x (List.mem_cons_of_mem _ h))
      exact ⟨.hit ok,.left perm⟩
    | hit => exact (apart _ (List.mem_cons_self ..) (List.mem_cons_self ..)).elim

theorem decode_append (xs ys : Tape) : decode (xs++ys) = decode xs ++ decode ys := List.filterMap_append

theorem decode_erase (xs : Tape) : decode (erase xs) = [] := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

def events (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (t : Task) (w : World) (ticks : List Nat) :=
  (trace (stock p cfg policy) World.memory t w ticks).events

def tape (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (t : Task) (w : World) (ticks : List Nat) :=
  (events p cfg policy t w ticks).map actual

theorem tape_append (ran : Schedule.run p cfg policy t w xs = .ok (u,z)) :
    tape p cfg policy t w (xs++ys) = tape p cfg policy t w xs ++ tape p cfg policy u z ys := by
  simp only [tape,events,trace_append,History.then,stock_result,ran,List.map_append]

/-- Select a worker only between two boundaries of the recording. -/
def interval (start finish : Tape) (path : List Bool) (middle : List (Event Memory)) :=
  erase start ++ middle.map (reported path) ++ erase finish

theorem Segment.select {loop : Loop q head}
    (seg : Segment p cfg policy path loop v b n t w i during u z j last)
    (enter : Schedule.run p cfg policy s m start = .ok (t,w)) (split : ticks = start ++ during ++ rest) :
    let picked := interval (tape p cfg policy s m start) (tape p cfg policy u z rest) path (events p cfg policy t w during)
    Selection (tape p cfg policy s m ticks) picked ∧ decode picked = expected v b i j := by
  constructor
  · rw [split,List.append_assoc,tape_append enter,tape_append seg.ran,←List.append_assoc]
    exact (Selection.blank.append Selection.branch).append Selection.blank
  · simp only [interval,decode_append,decode_erase,List.nil_append,List.append_nil]
    rw [decode,List.filterMap_map]
    exact seg.writes.2

end ViveProofs.Traversal.Stores
