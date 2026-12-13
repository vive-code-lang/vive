-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Hole.Travel

/-! Each backedge carries the new hole and remaining distance. At
    zero distance the live image represents the original sequence
    with its vacancy at the requested position. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Hole
open Adapter

structure Phase where
  again : Bool
  active : Bool
  deriving DecidableEq
abbrev Input (α : Type) [Resident α] (k : Phase) := Sample (Trip.active (α:=α)) k.active
def pick (again : Bool) (x : Trip α) : Sigma (Input α) := ⟨⟨again,x.active⟩,x,rfl⟩
theorem running (x : Input α k) (on : k.active) : x.val.count ≠ 0 := of_decide_eq_true (x.property.trans on)

inductive Mark where | hole | step | count | size | sum | next | left
  deriving DecidableEq
abbrev Frame := Template Mark Bool
abbrev Slot := Symbol Mark Bool
def reg (k : Mark) : Slot := .word (.ref k)

def values (x : Trip α) : Env Mark Bool where
  scalar
    | .hole => x.offset.toUInt64 | .step => x.stride.toUInt64 | .count => x.count.toUInt64 | .size => x.v.cap.toUInt64
    | .sum => (x.offset+x.stride).toUInt64 | .next => x.index.toUInt64 | .left => (x.count-1).toUInt64
  object k := if k then (x.v.hole x.neighbor).storage else (x.v.hole x.first).storage
  policy := x.r.policy
  memory _ := x.r.mem
def env (k : Phase) (x : Input α k) := values x.val

def input : Frame := #[.object false,reg .hole,reg .step,reg .count,reg .size]
def start (again : Bool) := input ++ #[if again then reg .hole else .vacant]
def advanced : Frame := #[.object true,reg .next,reg .step,reg .left,reg .size,reg .next]

def scheme : Flow.Scheme (Input α) Mark Bool where
  world := env
  site k := ⟨0,start k.again,0⟩
  result _ x := ⟨true,x.val.output,x.val.r.mem⟩
  potential _ x := x.val.count+1
  target k := if k.active then .more ⟨0,advanced,0⟩ else .done ⟨true,input,0⟩

private theorem head {x : Trip α} (h : x.count ≠ 0) :
    (values (x.next h)).slots (start true) = (values x).slots advanced := by
  let fields (n : Nat) := #[some (x.v.hole x.neighbor).storage,word x.index.toUInt64,word x.stride.toUInt64,
    word n.toUInt64,word x.v.cap.toUInt64,word x.index.toUInt64]
  change fields (x.next h).count = fields (x.count-1)
  rw [x.decrements h]

theorem sound : (scheme (α:=α)).sound := by
  rintro ⟨again,on⟩ x
  cases on
  · have z : x.val.count = 0 := Classical.byContradiction (of_decide_eq_false x.property)
    refine ⟨?_,Nat.succ_le_succ (Nat.zero_le _)⟩
    change Flow.End.mk true x.val.output x.val.r.mem = Flow.End.mk true x.val.args x.val.r.mem
    rw [Trip.output,Trip.args,z,x.val.stopped z]
  · have more : x.val.count ≠ 0 := of_decide_eq_true x.property
    let y := x.val.next more
    refine ⟨pick true y,rfl,rfl,?_,?_⟩
    · exact congrArg (fun s => Flow.Site.mk 0 s x.val.r.mem) (head more)
    · change 1+((x.val.next more).count+1) ≤ x.val.count+1
      rw [x.val.decrements more]; omega

end Hole

end Vive.Core.Reference.Library.WordDeque
