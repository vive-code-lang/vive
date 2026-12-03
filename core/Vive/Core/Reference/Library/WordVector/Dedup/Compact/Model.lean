-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Dedup.Scan.Reader
import Vive.Core.Reference.Library.WordVector.Cursor.Finish

/-! The compacting pass keeps one pending survivor. Equal words leave
    that survivor pending, and a different word commits the survivor
    to the prefix before taking its place. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Dedup
open Adapter

namespace Compact

inductive Flag where | fresh | equal | distinct
  deriving DecidableEq
abbrev Event := Scan.Event
inductive Phase where | start (found : Bool) | loop (flag : Flag) (test : Event)
  deriving DecidableEq

def Phase.all : List Phase :=
  [.start false,.start true] ++ [Flag.fresh,.equal,.distinct].flatMap fun f =>
    [Phase.loop f .stop,.loop f .equal,.loop f .distinct]
theorem Phase.covers (k : Phase) : k ∈ Phase.all := by
  cases k with
  | start b => cases b <;> decide
  | loop f e => cases f <;> cases e <;> decide

def pos (r : Request) := (find r.vec).getD 0
def found (r : Request) := (find r.vec).isSome

theorem located (r : Request) (hit : found r) : find r.vec = some (pos r) := by
  unfold pos found at *
  cases e : find r.vec
  · simp [e] at hit
  · rfl

structure Point where
  r : Request
  kept : Buffer
  holes : Nat
  prior : UInt64
  rest : Words

namespace Point
def start (r : Request) : Point :=
  ⟨r,r.vec.front (pos r),0,r.vec.get (pos r),r.vec.tail (pos r+1)⟩
def candidate (x : Point) := x.rest.headD 0
def event (x : Point) := if x.rest = [] then Scan.Event.stop else if x.prior = x.candidate then .equal else .distinct
def skip (x : Point) := {x with rest := x.rest.tail, holes := x.holes+1}
def save (x : Point) := {x with kept := x.kept.push x.prior, prior := x.candidate, rest := x.rest.tail}
def finish (x : Point) := x.kept.extend (squeeze (x.prior::x.rest))
def cost (x : Point) : Phase → Nat
  | .start _ => 2*x.r.vec.len+2 | .loop .. => x.rest.length+1
def units (x : Point) : Phase → Nat
  | .start _ => x.r.vec.len | .loop .. => 0
def expected (x : Point) : Phase → Buffer
  | .start _ => result x.r.vec | .loop .. => x.finish
def compatible (x : Point) : Phase → Prop
  | .start b => x = start x.r ∧ found x.r = b
  | .loop _ e => x.event = e

theorem enter (r : Request) (h : found r) : (start r).finish = result r.vec := by
  obtain ⟨live,same⟩ := partition r.vec (located r h)
  rw [Buffer.tail_live live] at same
  exact same

theorem rest_le (r : Request) : (start r).rest.length ≤ r.vec.len := by simp [start]
theorem ends {x : Point} (h : x.event = .stop) : x.rest = [] := by
  unfold event at h
  split at h
  · assumption
  · split at h <;> contradiction

theorem term {x : Point} (h : x.event = .stop) : x.finish = x.kept.push x.prior := by
  rw [finish,ends h]; change x.kept.extend [x.prior] = _
  rw [←Buffer.extend_push,Buffer.extend_nil]

theorem has {x : Point} (h : x.event ≠ .stop) : x.rest = x.candidate::x.rest.tail := by
  unfold event at h
  cases e : x.rest
  · simp [e] at h
  · simp [candidate,e]

theorem same {x : Point} (h : x.event = .equal) : x.prior = x.candidate := by
  unfold event at h
  split at h
  · contradiction
  · split at h <;> first | assumption | contradiction

theorem diff {x : Point} (h : x.event = .distinct) : x.prior ≠ x.candidate := by
  unfold event at h
  split at h
  · contradiction
  · split at h <;> first | assumption | contradiction

theorem skipped {x : Point} (h : x.event = .equal) : x.skip.finish = x.finish := by
  have tail := has (x := x) (by simp [h])
  have eq := same h
  calc
    x.skip.finish = x.kept.extend (squeeze (x.candidate::x.rest.tail)) := by simp [skip,finish,eq]
    _ = x.finish := by conv => rhs; rw [finish,tail,squeeze,if_pos eq]

theorem saved {x : Point} (h : x.event = .distinct) : x.save.finish = x.finish := by
  have tail := has (x := x) (by simp [h])
  have eq := diff h
  calc
    x.save.finish = x.kept.extend (x.prior::squeeze (x.candidate::x.rest.tail)) := Buffer.extend_push ..
    _ = x.finish := by conv => rhs; rw [finish,tail,squeeze,if_neg eq]
end Point

abbrev Input (k : Phase) := {x : Point // x.compatible k}
def begin_ (r : Request) : Input (.start (found r)) := ⟨Point.start r,rfl,rfl⟩
def check (x : Point) (f : Flag) : Input (.loop f x.event) := ⟨x,rfl⟩
def args (v : Buffer) := #[some v.owner]

end Compact

end Dedup

end Vive.Core.Reference.Library.WordVector
