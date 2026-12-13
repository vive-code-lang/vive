-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Contiguous.Slots

/-! Each selected transfer supplies its physical preconditions.
    In a dense ring the adjacent exchange is safe after packing,
    or immediately when all positions are occupied. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Contiguous
open Image.Blocks

open Adapter

variable {before after : Image α}
private theorem Transfer.exec (t : Transfer before first stop dst after)
    (slot : Image.Holds f i before) (a : Image.Address f x first)
    (b : Image.Address f y stop) (c : Image.Address f z dst) :
    runOp policy f m (.smoveWithin i x y z) = .ok ⟨true,f.set! i (some after.storage),m⟩ := by
  have end_ : Image.Address f y (first+(stop-first)) := by rwa [Nat.add_sub_of_le t.ordered]
  rw [slot.transfer a c end_ t.valid,t.result]

private theorem exchange (v : Ring α) (d : Nat) (size : d+v.len ≤ v.cap)
    (slot : Image.Holds f i (reversed v d)) (a : Image.Address f x d)
    (b : Image.Address f y (d+v.low)) (c : Image.Address f z (d+v.len)) :
    runOp policy f m (.srotate i x y z) = .ok ⟨true,f.set! i (some (linear v d).storage),m⟩ := by
  have len : d+(back v).length+(front v).length ≤ v.cap := by
    rw [Nat.add_assoc,←List.length_append,total]; exact size
  have cut : Image.Address f y (d+(back v).length) := by rwa [back_size]
  have end_ : Image.Address f z (d+(back v ++ front v).length) := by rwa [total]
  rw [Image.Blocks.run len slot a cut end_,splice]; rfl

private def marked (f : Frame) (i : Nat) (x y z : Arg) (src : State) (a b c : Mark) :=
  f.object? i = some (.atom src) ∧ f.number? x = some (key a) ∧ f.number? y = some (key b) ∧ f.number? z = some (key c)
instance (f : Frame) (i x y z src a b c) : Decidable (marked f i x y z src a b c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private theorem update (x : Input α s) (f : Frame) (k : State) :
    (env x).slots (f.set! i (obj k)) = ((env x).slots f).set! i (some (image x k).storage) := by
  rw [←stored,Env.put]; rfl

private def move? (s : Route) (i : Nat) (x y z : Arg) (f : Frame) (m : Nat) (src dst : State) (a b c : Mark)
    (w : ∀ r : Input α s, Transfer (image r src) (loc r a) (loc r b) (loc r c) (image r dst)) :
    Option (Adapter.Effect (env (α:=α) (s:=s)) (.smoveWithin i x y z) f m) :=
  if h : marked f i x y z src a b c then
    some ⟨true,f.set! i (obj dst),m,fun r => by
      obtain ⟨k,u,v,t⟩ := h
      dsimp only
      rw [update]
      exact (w r).exec (held r f k) (arg r f u) (arg r f v) (arg r f t)⟩ else none

private def swap? (s : Route) (i : Nat) (x y z : Arg) (f : Frame) (m : Nat) (src : State)
    (w : ∀ r : Input α s, image r src = reversed (ring r) (dest (ring r) s)) :
    Option (Adapter.Effect (env (α:=α) (s:=s)) (.srotate i x y z) f m) :=
  if h : marked f i x y z src (position s) .cut .stop then
    some ⟨true,f.set! i (obj .done),m,fun r => by
      obtain ⟨k,u,v,t⟩ := h
      have slot := held r f k
      rw [w r] at slot
      have first := arg r f u
      rw [place] at first
      dsimp only
      rw [update]
      exact exchange (ring r) _ (fits r.val.valid (path r)).2 slot first (arg r f v) (arg r f t)⟩ else none

private def toFront (x : Input α .front) := toward_front (wrappedPath x (by decide)) (path x).2
private def toBack (x : Input α .back) := toward_back (wrappedPath x (by decide)) (path x).2.2
private def packed (x : Input α .full) := already_packed (wrappedPath x (by decide)) (path x).2.2

def movement (s : Route) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (env (α:=α) (s:=s)) op f m) :=
  match s,op with
  | .front,.smoveWithin i x y z =>
    move? .front i x y z f m .old .shifted .zero .low .high (fun r => (toFront r).1) <|>
    move? .front i x y z f m .shifted .done .head .cap .zero (fun r => (toFront r).2)
  | .back,.smoveWithin i x y z =>
    move? .back i x y z f m .old .front .head .cap .low (fun r => pack_front (wrappedPath r (by decide))) <|>
    move? .back i x y z f m .front .done .zero .low .len toBack
  | .endPack,.smoveWithin i x y z =>
    move? .endPack i x y z f m .old .back .zero .low .free (fun r => pack_back (wrappedPath r (by decide)))
  | .startPack,.smoveWithin i x y z =>
    move? .startPack i x y z f m .old .front .head .cap .low (fun r => pack_front (wrappedPath r (by decide)))
  | .full,.srotate i x y z => swap? .full i x y z f m .old packed
  | .endPack,.srotate i x y z => swap? .endPack i x y z f m .back (fun _ => rfl)
  | .startPack,.srotate i x y z => swap? .startPack i x y z f m .front (fun _ => rfl)
  | _,_ => none

end Contiguous

end Vive.Core.Reference.Library.WordDeque
