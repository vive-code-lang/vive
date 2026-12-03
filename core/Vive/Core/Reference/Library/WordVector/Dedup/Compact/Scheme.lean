-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Dedup.Compact.Model

/-! One path handles the unchanged vector. The other enters the
    compaction loop, which either skips a duplicate, saves a word or
    releases the final pending word into the kept prefix. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Dedup
open Adapter

namespace Compact

inductive Mark where | cut | prior | candidate
  deriving DecidableEq
inductive State where | original | opened | live | skipped | saved | sealed | finished
  deriving DecidableEq
abbrev Slot := Symbol Mark (Payload Mark State)
abbrev Frame := Structured Mark State

def obj (s : State) : Slot := .object (.atom s)
def lit (n : UInt64) : Slot := .word (.lit n)
def reg (k : Mark) : Slot := .word (.ref k)
def loan (k : Mark) : Slot := .object (.ref (.word (.ref k)))
def view : Slot := .object (.ref (.atom .original))

def Point.cursor (p : Point) := Cursor.live p.kept (p.holes+1) p.rest
def Point.last (p : Point) := p.kept.push p.prior

def values (x : Input k) : Env Mark State where
  scalar
    | .cut => (pos x.val.r).toUInt64
    | .prior => x.val.prior
    | .candidate => x.val.candidate
  object
    | .original => x.val.r.vec.owner
    | .opened => Cursor.start x.val.r.vec (pos x.val.r)
    | .live => x.val.cursor
    | .skipped => x.val.skip.cursor
    | .saved => x.val.save.cursor
    | .sealed => Cursor.live x.val.last x.val.holes []
    | .finished => x.val.last.owner
  policy := x.val.r.policy
  memory _ := x.val.r.mem
  units := x.val.units k

abbrev env (x : Input k) := (values x).structured

def flag : Flag → Slot | .fresh => .vacant | .equal => lit 1 | .distinct => lit 0
def slots (f : Flag) (c : State) (w : Mark) : Frame :=
  #[.vacant,obj c,reg w,.vacant,flag f,reg .cut,.vacant,loan w,.vacant]

def source : Phase → Flow.Site Frame Nat
  | .start _ => ⟨0,#[obj .original,.vacant,.vacant,.vacant,.vacant,.vacant,.vacant,.vacant,.vacant],0⟩
  | .loop f _ => ⟨6,slots f .live .prior,0⟩

def target : Phase → Flow.Target Frame Nat
  | .start false => .done ⟨true,#[obj .original],0⟩
  | .start true => .more ⟨6,slots .fresh .live .prior,0⟩
  | .loop _ .stop => .done ⟨true,#[obj .finished],0⟩
  | .loop _ .equal => .more ⟨6,slots .equal .skipped .prior,0⟩
  | .loop _ .distinct => .more ⟨6,slots .distinct .saved .candidate,0⟩

def scheme : Flow.Scheme Input Mark (Payload Mark State) where
  world _ := env
  site := source
  result phase x := ⟨true,args (x.val.expected phase),x.val.r.mem⟩
  potential phase x := x.val.cost phase
  target := target

private theorem smaller {x : Point} (h : x.event ≠ .stop) : 1+(x.rest.tail.length+1) ≤ x.rest.length+1 := by
  have items := congrArg List.length (Point.has h)
  simp only [List.length_cons] at items; omega

theorem sound : scheme.sound := by
  intro k x
  cases k with
  | start hit =>
    cases hit
    · have miss : find x.val.r.vec = none := by
        have yes : (find x.val.r.vec).isSome = false := x.property.2
        cases e : find x.val.r.vec <;> simp_all
      constructor
      · change Flow.End.mk true (args (result x.val.r.vec)) x.val.r.mem = _
        rw [intact _ miss]; rfl
      · change x.val.r.vec.len+1 ≤ 2*x.val.r.vec.len+2; omega
    · have enter : x.val.finish = result x.val.r.vec := by
        exact (congrArg Point.finish x.property.1).trans (Point.enter x.val.r x.property.2)
      refine ⟨⟨_,check x.val .fresh⟩,rfl,?_,rfl,?_⟩
      · change Flow.End.mk true (args x.val.finish) x.val.r.mem = Flow.End.mk true (args (result x.val.r.vec)) x.val.r.mem
        rw [enter]
      · have tail : x.val.rest.length ≤ x.val.r.vec.len := by
          rw [congrArg (fun p : Point => p.rest.length) x.property.1]; exact Point.rest_le _
        change (x.val.r.vec.len+1)+(x.val.rest.length+1) ≤ 2*x.val.r.vec.len+2
        omega
  | loop f e =>
    have act : x.val.event = e := x.property
    cases e with
    | stop =>
      constructor
      · change Flow.End.mk true (args x.val.finish) x.val.r.mem = _
        rw [Point.term act]; rfl
      · exact Nat.succ_le_succ (Nat.zero_le _)
    | equal =>
      refine ⟨⟨_,check x.val.skip .equal⟩,rfl,?_,rfl,smaller (x := x.val) (by simp [act])⟩
      exact congrArg (fun v => Flow.End.mk true (args v) x.val.r.mem) (Point.skipped act)
    | distinct =>
      refine ⟨⟨_,check x.val.save .distinct⟩,rfl,?_,rfl,smaller (x := x.val) (by simp [act])⟩
      exact congrArg (fun v => Flow.End.mk true (args v) x.val.r.mem) (Point.saved act)

end Compact

end Dedup

end Vive.Core.Reference.Library.WordVector
