-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Ordered.Visits
import ViveProofs.Libraries.BTree.Mutable.Cursor.Set.Header

namespace ViveProofs.Libraries.Authored.Catalog.Ordered

open Vive.Core Reference Library BTree

namespace SetVisits

open BTree.Mutable.Cursor (image path stepPost)
open BTree.Mutable.Cursor.Set

structure Bound (plan : StructuralKeys.Plan) extends Direction.StartAt plan where
  end_ : Range.Mark v

structure Ticket (plan : StructuralKeys.Plan) extends Visits.Visit plan where
  unit_ : v.value rank = .word 0

abbrev Source : Method → StructuralKeys.Plan → Type
  | .start => Direction.StartAt
  | .bound => Bound
  | .next | .close => Visits.Walk
  | .put => Ticket

def initial (x : Direction.StartAt k) (lim : Range.Bound x.v) :=
  let b := x.dir != 0
  x.toBudget.spec (Open.args lim x.dir b none) (Open.post lim x.dir b x.policy x.z x.mem)

def model : (op : Method) → Keyed.Model (Source op)
  | .start => fun _ x => initial x none
  | .bound => fun _ x => initial x.toStartAt x.end_
  | .next => fun _ x => x.toBudget.spec (Next.args x.v x.dir x.path none)
      (stepPost Next.args x.v x.dir x.path x.cut x.mem)
  | .put => fun _ x => x.toBudget.exact_ #[some (wrap x.item),none] true #[none,some (wrap (image x.v x.dir x.path))] x.mem
  | .close => fun _ x => x.toBudget.exact_ #[some (wrap (image x.v x.dir x.path)),none] true #[none,some (wrap x.v.object)]
      (release (path x.path) x.mem)

theorem applies (op : Method) (impl : op.Impl p q key) (x : Source op key) : (model op key x).run p q := by
  cases op with
  | start =>
    have g : Open.Layout p q x.v.projection false := by rw [x.order];exact impl
    exact Open.worker none x.dir g x.tree
  | bound =>
    have g : Open.Layout p q x.v.projection true := by rw [x.order];exact impl
    exact Open.worker (some x.end_) x.dir g x.tree
  | next => exact Next.worker impl x.ready
  | put => exact x.toBudget.proved (Put.worker impl x.valid x.ready x.live x.unit_)
  | close => exact x.toBudget.proved (Close.worker impl x.v x.dir x.path)

def info (op : Method) : Description :=
  let cursor := domain ++ " and a set cursor at an ordered cut"
  let claim := "BTree.Mutable.Cursor.Set."
  let refusal := "Path allocation is refused and returns the set"
  match op with
  | .start => ⟨claim ++ "Open.worker",domain,"Opens at the selected endpoint",refusal,
      "Preserves the set with an exact allocation receipt"⟩
  | .bound => ⟨claim ++ "Open.worker",domain ++ " and a valid key bound","Opens at the exact directional cut",refusal,
      "Preserves the query and set with an exact allocation receipt"⟩
  | .next => ⟨claim ++ "Next.worker",cursor,"Returns a visit with the original key and slot",
      "Exhaustion returns the original cursor","Preserves memory and the path allocation"⟩
  | .put => ⟨claim ++ "Put.worker","A set visit whose private map value was zero",
      "Restores the original key and the complete map","Always returns","Preserves the advanced path and memory"⟩
  | .close => ⟨claim ++ "Close.worker",cursor,"Returns the set","Always returns","Releases the path"⟩

def rule (op : Method) (rs : List Record) (key : Ty) :=
  keyed rs key (info op) (model op) (fun p q k => op.read p q k) (applies op)

def registry (rs : List Record) : Registry := fun name types =>
  match types, methods.find? (·.name == name) with
  | [key],some op => some (rule op rs key)
  | _,_ => none

end SetVisits

end ViveProofs.Libraries.Authored.Catalog.Ordered
