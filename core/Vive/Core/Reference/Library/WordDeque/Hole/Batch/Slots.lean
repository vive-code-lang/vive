-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Hole.Path

/-! The contiguous worker can reach at most four positions on a trip.
    The direction and whether the path crosses the end distinguish its
    four possible routes. -/
namespace Vive.Core.Reference.Library.WordDeque.Hole
variable {α : Type} [Resident α]
open Adapter

def Trip.spec (x : Trip α) : Call := ⟨x.args,x.r.mem,x.r.policy,x.count,true,x.output,x.r.mem⟩

namespace Batch
inductive Site where | start | edge | across | finish
  deriving DecidableEq
def progress (t : Trip α) : Site → Nat
  | .start => 0 | .edge => t.room | .across => t.room+1 | .finish => t.count
inductive Mark where
  | pos (site : Site) (next : Bool)
  | stride | count | cap | last | gap | gapPlus | rest
  deriving DecidableEq
def loc (t : Trip α) : Mark → Nat
  | .pos i inc => t.spot (progress t i) + inc.toNat
  | .stride => t.stride | .count => t.count | .cap => t.v.cap | .last => t.v.cap-1
  | .gap => t.room | .gapPlus => t.room+1 | .rest => t.count-(t.room+1)
abbrev Frame := Template Mark Site
def values (t : Trip α) : Env Mark Site where
  scalar k := (loc t k).toUInt64
  object i := (t.image (progress t i)).storage
  policy := t.r.policy
  memory _ := t.r.mem
  units := t.count
def fields (i : Site) (n : Number Mark) : Frame :=
  #[.object i,.word (.ref (.pos i false)),.word (.ref .stride),.word n,.word (.ref .cap)]
def pattern : Pattern Mark Site := ⟨fields .start (.ref .count),true,fields .finish (.lit 0),0⟩
theorem meaning (t : Trip α) : pattern.eval (values t) = t.spec := by
  change Call.mk (t.frame (t.point 0) t.count) _ _ _ _ (t.frame (t.point t.count) 0) _ = _
  rw [Trip.origin,Trip.target]; rfl

structure Route where
  forward : Bool
  cross : Bool
  deriving DecidableEq
abbrev Long (α : Type) [Resident α] := {t : Trip α // 2 ≤ t.count}
def classify (x : Long α) : Route := ⟨x.val.forward,decide (x.val.room < x.val.count)⟩
abbrev Input (α : Type) [Resident α] := Sample (classify (α:=α))
abbrev trip (x : Input α k) := x.val.val
abbrev env (x : Input α k) := values (trip x)
theorem direction (x : Input α k) : (trip x).forward = k.forward := congrArg Route.forward x.property
theorem crosses (x : Input α k) : decide ((trip x).room < (trip x).count) = k.cross := congrArg Route.cross x.property

def Route.gap (k : Route) (next : Bool) : Mark :=
  if k.forward then (if next then .gapPlus else .gap) else .pos .start next
theorem gap (x : Input α k) (n : Bool) : loc (trip x) (k.gap n) = (trip x).room+n.toNat := by
  unfold Route.gap
  cases f : k.forward <;> cases n <;>
    simp [loc,progress,Trip.room,Trip.spot,Trip.offset,direction x,f]

structure Leg where
  src : Site
  dst : Site
  width : Mark
def Route.leg (k : Route) (first : Bool) : Leg :=
  if k.cross then (if first then ⟨.start,.edge,k.gap false⟩ else ⟨.across,.finish,.rest⟩)
  else ⟨.start,.finish,.count⟩

structure Path (t : Trip α) (l : Leg) : Prop where
  distance : progress t l.src + loc t l.width = progress t l.dst
  fits : progress t l.dst ≤ t.count
  line : t.line (progress t l.src) (loc t l.width)

theorem path (x : Input α k) (first : Bool) : Path (trip x) (k.leg first) := by
  have eq := crosses x
  unfold Route.leg
  split
  · rename_i h
    have c := of_decide_eq_true (eq.trans h)
    split
    · constructor
      · simp [progress,gap x]
      · exact Nat.le_of_lt c
      · rw [gap x]; exact (trip x).initialLine (Nat.le_of_lt c) (Nat.le_refl _)
    · exact ⟨Nat.add_sub_of_le c,Nat.le_refl _,(trip x).restLine c⟩
  · rename_i h
    have c : (trip x).count ≤ (trip x).room := by simpa [←eq] using h
    exact ⟨Nat.zero_add _,Nat.le_refl _,(trip x).initialLine (Nat.le_refl _) c⟩

theorem Path.straight {x : Input α k} (p : Path (trip x) l) :
    if (trip x).forward then
      loc (trip x) (.pos l.src false) + loc (trip x) l.width = loc (trip x) (.pos l.dst false)
    else loc (trip x) (.pos l.dst false) + loc (trip x) l.width = loc (trip x) (.pos l.src false) := by
  have q := p.line
  rw [Trip.line,p.distance] at q
  exact q

end Batch
end Vive.Core.Reference.Library.WordDeque.Hole
