-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Ordered.Direction

namespace ViveProofs.Libraries.Authored.Catalog.Ordered

open Vive.Core Reference Library BTree
open StructuralKeys (Plan)
open IndexedSort (Post)

namespace Shared

open BTree.Range

structure Single (k : Plan) extends TreeAt k where
  bound : Mark v
structure Full (k : Plan) extends TreeAt k where
  lo : Mark v
  hi : Mark v
structure Position (k : Plan) extends TreeAt k where
  cut : Range.Interval
  paths : Range.Paths
  ready : Range.Ready v cut paths

abbrev Source : Range.Method → Plan → Type
  | .all => TreeAt
  | .upper | .lower => Single
  | .full => Full
  | _ => Position

def openOne (x : Single k) (b : Bool) :=
  x.toBudget.spec (One.args x.bound ⟨0,0⟩ none) fun ok dst m =>
    ∃ i out, Range.Window (One.low x.bound b) (One.high x.bound b) i ∧ ok = out.isSome ∧ dst = One.args x.bound i out ∧
      AcquiredBoth x.v i x.policy x.mem (Traversal.needed x.v x.z) out m

def step (x : Position k) (b : Bool) :=
  x.toBudget.spec (Reader.args x.v x.cut x.paths none) fun ok dst m =>
    let y := x.cut.next b
    ∃ out, ok = decide x.cut.live ∧ dst = Reader.args x.v y out (Range.pair x.v x.cut b) ∧
      m = x.mem ∧ Range.Ready x.v y out ∧ Shift.Update x.paths out x.cut b

def model : (op : Range.Method) → Keyed.Model (Source op)
  | .all => fun _ x => x.toBudget.spec (All.args x.v none) (All.post x.v x.policy x.mem (Traversal.needed x.v x.z))
  | .lower => fun _ x => openOne x false
  | .upper => fun _ x => openOne x true
  | .full => fun _ x => x.toBudget.spec (Both.args x.lo x.hi ⟨0,0⟩ none) fun ok dst m =>
      ∃ i, Range.Window (some x.lo) (some x.hi) i ∧ Both.post x.lo x.hi i x.policy x.mem (Traversal.needed x.v x.z) ok dst m
  | .front => fun _ x => step x false
  | .back => fun _ x => step x true
  | .clone => fun _ x => x.toBudget.spec (Clone.args x.v x.cut x.paths none) (Clone.post x.v x.cut x.paths x.policy x.mem)

theorem one_ (w : One.Layout p q k b) (x : Single k) : (openOne x b).run p q := by
  have g : One.Layout p q x.v.projection b := by rw [x.order]; exact w
  obtain ⟨i,pos⟩ := Range.Window.choose (One.low x.bound b) (One.high x.bound b)
  obtain ⟨n,_,_,ran,spec⟩ := One.worker (pol:=x.policy) (m:=x.mem) g x.bound x.tree pos
  exact ⟨n,_,_,_,ran,i,_,pos,rfl,rfl,spec⟩

theorem advance (w : Reader.Layout p q b) (x : Position k) : (step x b).run p q := by
  obtain ⟨n,t,ran,spec⟩ := Reader.worker (pol:=x.policy) (m:=x.mem) w x.ready
  exact ⟨n,_,_,_,ran,t,rfl,rfl,rfl,spec⟩

theorem applies (op : Range.Method) (w : op.Impl p q k) (x : Source op k) : (model op k x).run p q := by
  cases op with
  | all =>
    obtain ⟨n,t,_,ran,spec⟩ := All.worker (pol:=x.policy) (m:=x.mem) w x.tree
    exact ⟨n,_,_,_,ran,t,rfl,rfl,spec⟩
  | lower => exact one_ w x
  | upper => exact one_ w x
  | full =>
    have g : Both.Layout p q x.v.projection := by rw [x.order]; exact w
    obtain ⟨i,pos⟩ := Range.Window.choose (some x.lo) (some x.hi)
    obtain ⟨n,t,_,ran,spec⟩ := Both.worker (pol:=x.policy) (m:=x.mem) g x.tree pos
    exact ⟨n,_,_,_,ran,i,pos,t,rfl,rfl,spec⟩
  | front => exact advance w x
  | back => exact advance w x
  | clone =>
    obtain ⟨n,t,_,ran,spec⟩ := Clone.worker (pol:=x.policy) (m:=x.mem) w x.ready
    exact ⟨n,_,_,_,ran,t,rfl,rfl,spec⟩

def info (op : Range.Method) : Description :=
  let live_ := domain ++ " and prepared range stacks"
  let frame := "Preserves map and bounds, retires the first path on a second allocation denial"
  let open_ := "Starts at the inclusive or exclusive bounds of the eligible rank interval"
  let claim := "BTree.Range."
  match op with
  | .all => ⟨claim ++ "All.worker",domain,"Covers the whole ordered tree",alloc,frame⟩
  | .full => ⟨claim ++ "Both.worker",domain ++ " and valid needles",open_,
      "Invalid bounds on a nonempty tree or a denied allocation",frame⟩
  | .lower | .upper => ⟨claim ++ "One.worker",domain ++ " and a valid needle",open_,alloc,frame⟩
  | .front | .back => ⟨claim ++ "Reader.worker",live_,"Borrows and advances the designated end once",absent,keep⟩
  | .clone => ⟨claim ++ "Clone.worker",live_,"Copies both live paths and preserves the original",alloc,frame⟩

def rule (op : Range.Method) (rs : List Record) (ty : Ty) :=
  keyed rs ty (info op) (model op) (fun p q pr => op.read p q pr) (applies op)

def registry (rs : List Record) : Registry := fun name tys =>
  match tys, Range.methods.find? (·.name == name) with
  | k::_,some m => some (rule m rs k)
  | _,_ => none

end Shared

end ViveProofs.Libraries.Authored.Catalog.Ordered
