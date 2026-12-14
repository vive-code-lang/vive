-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Shrink.Model
import Vive.Core.Reference.Library.Adapter.Structure

namespace Vive.Core.Reference.Library.WordSet.Shrink
variable {K : Type} [Key K]
open Adapter

inductive Status where | keep | resize (prefer ok : Bool)
  deriving DecidableEq
def Status.issued : Status → Bool | .keep => false | .resize .. => true
def Status.prefer : Status → Bool | .keep => false | .resize b _ => b
def Status.ok : Status → Bool | .keep => true | .resize _ b => b

def classify (r : Request fit K) :=
  if r.active then Status.resize (decide (r.t.len<r.floor.toNat)) r.result.ok else .keep
variable (K) in
abbrev Group (fit : Bool) := Sample (classify (K:=K) (fit:=fit))

structure Facts (r : Request fit K) (s : Status) : Prop where
  issued : r.active=s.issued
  prefer : s.issued → decide (r.t.len<r.floor.toNat)=s.prefer
  ok : r.result.ok=s.ok

theorem facts (r : Request fit K) : Facts r (classify r) := by
  unfold classify
  split
  · exact ⟨by assumption,fun _ => rfl,rfl⟩
  · have h : r.active=false := Bool.eq_false_iff.mpr (by assumption)
    exact ⟨h,by intro no; contradiction,by rw [r.inactive h]; rfl⟩
theorem known (x : Group K fit s) : Facts x.val s := by
  have h := facts x.val; rwa [x.property] at h

inductive Mark where
  | mask (new : Bool) | top (new : Bool) | free (new : Bool) | floor | cap | len | width
  deriving DecidableEq
inductive Data where | row (new : Bool) | dir (new : Bool)
  deriving DecidableEq
abbrev Part := Payload Mark Data
abbrev Slot := Symbol Mark Part

def model (fit : Bool) (s : Status) (x : Group K fit s) : Env Mark Data :=
  let r := x.val
  let table := fun (new : Bool) => if new then r.result.t else r.t
  { scalar
      | .mask b => mask (table b).cap | .top b => (table b).top.toUInt64 | .free b => (table b).links vacant
      | .floor => r.floor | .cap => r.t.cap.toUInt64 | .len => r.t.len.toUInt64 | .width => r.cap.toUInt64
    object
      | .row b => (table b).row.storage | .dir b => (table b).dir.owner
    memory m := if m=0 then r.mem else r.result.mem
    policy := r.policy
    units := Rehash.work r.t.slots }

variable (K) in
abbrev env (fit : Bool) (s : Status) := World.structured (model (K:=K) fit s)
def fields (b : Bool) : List Part :=
  [.atom (.row b),.atom (.dir b),.word (.ref (.mask b)),.word (.ref (.top b)),.word (.ref (.free b))]
def frame (fit b : Bool) : Structured Mark Data :=
  let t := (Payload.tuple (fields b)).symbol
  if fit then #[t] else #[t,.word (.ref .floor)]

def pat (fit : Bool) (s : Status) : Pattern Mark Part :=
  ⟨frame fit false,s.ok,frame fit s.issued,if s.issued then 1 else 0⟩

theorem meaning (fit : Bool) (s : Status) (x : Group K fit s) : (pat fit s).eval (env K fit s x)=spec x.val := by
  have h := known x
  simp only [spec,h.ok]
  cases s with
  | keep => rw [x.val.inactive h.issued]; cases fit <;> rfl
  | resize _ _ => cases fit <;> rfl

end Vive.Core.Reference.Library.WordSet.Shrink
