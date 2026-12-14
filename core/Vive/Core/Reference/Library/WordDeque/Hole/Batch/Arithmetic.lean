-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Hole.Batch.Slots

/-! Evaluate the direction and crossing tests, and track both physical
    endpoints through the worker's word arithmetic. -/
namespace Vive.Core.Reference.Library.WordDeque.Hole.Batch
variable {α : Type} [Resident α]
open Adapter

private theorem forward (x : Input α k) : IR.Cmp.eq.eval (trip x).stride.toUInt64 1 = k.forward := by
  let t := trip x
  have fit : t.v.cap < UInt64.size := t.r.valid.word
  have size : 2 < t.v.cap := Nat.lt_of_le_of_lt x.val.property t.count_lt
  rw [←direction x]
  change IR.Cmp.eq.eval t.stride.toUInt64 (1:Nat).toUInt64 = t.forward
  cases f : t.forward
  · simp only [Trip.stride,f,Bool.false_eq_true,↓reduceIte]
    rw [equals (by omega) (by decide)]
    simp [show t.v.cap-1 ≠ 1 by omega]
  · simp [Trip.stride,f,IR.Cmp.eval]

private theorem winds (x : Input α k) :
    IR.Cmp.lt.eval (loc (trip x) (k.gap false)).toUInt64 (trip x).count.toUInt64 = k.cross := by
  have i := (trip x).offset_lt
  have cap : (trip x).v.cap < UInt64.size := (trip x).r.valid.word
  have fit : (trip x).room < UInt64.size := by unfold Trip.room; split <;> omega
  rw [gap x false]
  change IR.Cmp.lt.eval (trip x).room.toUInt64 (trip x).count.toUInt64 = _
  rw [cmp_lt fit (trip x).fit]
  exact crosses x

def compare (k : Route) (op : IR.Cmp) (a b : Number Mark) :
    Option (Comparison (env (α:=α) (k:=k)) op a b) := match op,a,b with
  | .eq,.ref .stride,.lit n =>
    if h : n = 1 then some ⟨k.forward,fun x => by subst n; exact forward x⟩ else none
  | .lt,.ref n,.ref .count =>
    if h : n = k.gap false then some ⟨k.cross,fun x => by subst n; exact winds x⟩ else none
  | _,_,_ => none

private theorem advance (x : Input α k) (p : Path (trip x) l) (go : k.forward) (inc : Bool) :
    (loc (trip x) (.pos l.src inc)).toUInt64 + (loc (trip x) l.width).toUInt64 =
      (loc (trip x) (.pos l.dst inc)).toUInt64 := by
  have flat := p.straight
  rw [direction x,if_pos go] at flat
  rw [←UInt64.ofNat_add]
  congr 1
  change (trip x).spot _ + inc.toNat + _ = (trip x).spot _ + inc.toNat
  change (trip x).spot _ + _ = (trip x).spot _ at flat
  omega

private theorem retreat (x : Input α k) (p : Path (trip x) l) (go : ¬k.forward) :
    (loc (trip x) (.pos l.src false)).toUInt64 - (loc (trip x) l.width).toUInt64 =
      (loc (trip x) (.pos l.dst false)).toUInt64 := by
  have flat := p.straight
  rw [direction x,if_neg go] at flat
  rw [word_sub (by omega)]; congr 1; omega

private def leg? (k : Route) (l : Leg) (p : ∀ x : Input α k, Path (trip x) l)
    (op : IR.Bin) (a b : Number Mark) :
    Option (Calculation (env (α:=α) (k:=k)) op a b) := match op,a,b with
  | .add,.ref (.pos i inc),.ref n =>
    if h : k.forward ∧ i=l.src ∧ n=l.width then
      some ⟨.ref (.pos l.dst inc),fun x => by obtain ⟨go,rfl,rfl⟩ := h; exact advance x (p x) go inc⟩ else none
  | .sub,.ref (.pos i false),.ref n =>
    if h : ¬k.forward ∧ i=l.src ∧ n=l.width then
      some ⟨.ref (.pos l.dst false),fun x => by obtain ⟨go,rfl,rfl⟩ := h; exact retreat x (p x) go⟩ else none
  | _,_,_ => none

private theorem last (x : Input α k) :
    (trip x).v.cap.toUInt64-1 = ((trip x).v.cap-1).toUInt64 :=
  word_sub (show 1 ≤ (trip x).v.cap by have e := (trip x).offset_lt; omega)

private theorem remaining (x : Input α k) (go : k.forward) :
    ((trip x).v.cap-1).toUInt64-((trip x).spot 0).toUInt64 = (trip x).room.toUInt64 := by
  rw [Trip.room,direction x,if_pos go,Trip.spot,Trip.origin]
  have i := (trip x).offset_lt
  exact word_sub (show (trip x).offset ≤ (trip x).v.cap-1 by omega)

private theorem opposite (x : Input α k) (yes : k.cross) :
    let t := trip x
    (t.v.cap-1).toUInt64-(t.spot t.room).toUInt64 = (t.spot (t.room+1)).toUInt64 := by
  have cross := of_decide_eq_true ((crosses x).trans yes)
  have i := (trip x).validSpot (Nat.le_of_lt cross)
  dsimp only; rw [(trip x).crossing cross]
  exact word_sub (by omega)

private theorem rest (x : Input α k) (yes : k.cross) :
    (trip x).count.toUInt64-(loc (trip x) (k.gap true)).toUInt64 =
      ((trip x).count-((trip x).room+1)).toUInt64 := by
  rw [gap x true]
  exact word_sub (of_decide_eq_true ((crosses x).trans yes))

def calculate (k : Route) (op : IR.Bin) (a b : Number Mark) :
    Option (Calculation (env (α:=α) (k:=k)) op a b) := match op,a,b with
  | .sub,.ref .cap,.lit n =>
    if h : n=1 then some ⟨.ref .last,fun x => by subst n; exact last x⟩ else none
  | .sub,.ref .last,.ref (.pos .start false) =>
    if h : k.forward then some ⟨.ref .gap,fun x => remaining x h⟩ else none
  | .sub,.ref .last,.ref (.pos .edge false) =>
    if h : k.cross then some ⟨.ref (.pos .across false),fun x => opposite x h⟩ else none
  | .sub,.ref .count,.ref n =>
    if h : k.cross ∧ n=k.gap true then
      some ⟨.ref .rest,fun x => by obtain ⟨yes,rfl⟩ := h; exact rest x yes⟩ else none
  | .add,.ref .gap,.lit n =>
    if h : n=1 then some ⟨.ref .gapPlus,fun x => by subst n; exact (UInt64.ofNat_add (trip x).room 1).symm⟩ else none
  | .add,.ref (.pos i false),.lit n =>
    if h : n=1 then some ⟨.ref (.pos i true),fun x => by
      subst n; exact (UInt64.ofNat_add ((trip x).spot (progress (trip x) i)) 1).symm⟩ else none
  | op,a,b => leg? k (k.leg true) (fun x => path x true) op a b <|>
      leg? k (k.leg false) (fun x => path x false) op a b

end Vive.Core.Reference.Library.WordDeque.Hole.Batch
