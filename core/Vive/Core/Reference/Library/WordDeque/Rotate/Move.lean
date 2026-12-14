-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Rotate.Scheme
import Vive.Core.Reference.Library.WordDeque.Rotate.Long

/-! Both directions move one endpoint to the vacancy beyond the
    other. The rightward source computed from the previous physical
    head coincides with the logical last element. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Rotate
open Adapter

variable {q d : Operation}
abbrev Current (α : Type) [Resident α] (q d : Operation) (b : Bool) := Input α q (.loop d (.step b))
private def metrics (q : Operation) (k : Phase) : Image.Metrics (values (α:=α) q k) false α :=
  ⟨fun x => (request q k x).deq.image,.ref .len,.ref .cap,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
private def fromKey : Operation → Mark | .left => .head | .right => .wrapped
private def toKey : Operation → Mark | .left => .wrapped | .right => .prev

private theorem source (x : Current α q d b) :
    (env q (.loop d (.step b)) x).scalar (fromKey d) = (fromPos d x.val.r.deq).toUInt64 := by
  cases d
  · exact congrArg Nat.toUInt64 (start x.val.r.valid).symm
  · rfl
private theorem target (x : Current α q d b) :
    (env q (.loop d (.step b)) x).scalar (toKey d) = (toPos d x.val.r.deq).toUInt64 := by cases d <;> rfl

private theorem move (x : Current α q d b) (f : Frame) (h : Image.located f i false)
    (a : f.number? key = some (.ref (fromKey d))) (c : f.number? dst_ = some (.ref (toKey d))) :
    let e := env q (.loop d (.step b)) x
    runOp policy (e.slots f) m (.smove i key i dst_) = .ok ⟨true,e.slots (f.set! i (atom true)),m⟩ := by
  let r := x.val.r
  let e := env q (.loop d (.step b)) x
  have on : 0 < r.deq.len := x.val.live (active x.val x.property).1
  have spare : r.deq.len < r.deq.cap := x.val.spare
  have i₁ := origin d on
  have i₂ := space d spare
  have lt := Nat.lt_trans i₁ spare
  have source_ : Image.Holds (e.slots f) i r.deq.image := (metrics q (.loop d (.step b))).holds x h
  have r₁ : readArg (e.slots f) key = .ok (fromPos d r.deq).toUInt64 := by rw [←source x]; exact e.arg a
  have r₂ : readArg (e.slots f) dst_ = .ok (toPos d r.deq).toUInt64 := by rw [←target x]; exact e.arg c
  have p₁ : Image.Address (e.slots f) key (fromPos d r.deq) := ⟨_,r₁,r.valid.physical_word lt⟩
  have p₂ : Image.Address (e.slots f) dst_ (toPos d r.deq) := ⟨_,r₂,r.valid.physical_word i₂.2⟩
  dsimp only
  rw [source_.move p₁ p₂ (r.valid.position lt) (r.valid.position i₂.2) (r.valid.live i₁)
    (r.valid.vacant i₂.1 i₂.2),moved d r.valid on spare,Env.put]
  rfl

private def moving (q : Operation) (k : Phase) (op : Op) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (env (α:=α) q k) op f m) := match k,op with
  | .loop dir (.step _),.smove i a j b =>
    if h : i=j ∧ Image.located f i false ∧ f.number? a = some (.ref (fromKey dir)) ∧ f.number? b = some (.ref (toKey dir)) then
      some ⟨true,f.set! i (atom true),m,fun x => by
        obtain ⟨rfl,held,first,last⟩ := h; exact move x f held first last⟩ else none
  | _,_ => none

def primitive (q : Operation) (k : Phase) (op : Op) (f : Frame) (m : Nat) :=
  moving q k op f m <|> (metrics q k).effect? op f m <|> structured? (values (α:=α) q k) op f m

private theorem fullWrap (x : Input α q (.start .full)) :
    DequeRead.wrapped (x.val.deq.head+amount q x.val .left).toUInt64 x.val.deq.cap.toUInt64 =
      (x.val.deq.pos (amount q x.val .left)).toUInt64 :=
  x.val.valid.wrap _ (Nat.le_trans (amount_le (holds x.property).1) x.val.valid.bound)

private theorem sparseWrap (x : Current α q d b) :
    DequeRead.wrapped (added q x.val.r (.loop d (.step b))).toUInt64 x.val.r.deq.cap.toUInt64 =
      (bucket q x.val.r (.loop d (.step b))).toUInt64 := by
  cases d
  · exact x.val.r.valid.wrap _ x.val.r.valid.bound
  · let v := x.val.r.deq
    have on : 0 < v.len := x.val.live (active x.val x.property).1
    have valid : v.Valid := x.val.r.valid
    have ge := valid.bound
    have fit := valid.fits
    have small : v.prior < v.cap := valid.position (by omega)
    change DequeRead.wrapped (v.prior+v.len).toUInt64 v.cap.toUInt64 = (fromPos .right v).toUInt64
    rw [wrapped (by omega) valid.word,prev valid on]

def worker [DecidableEq Instr] (p : Checked) (q : Operation) : (k : Phase) → Summarize (env (α:=α) q k) p
  | .start (.sparse d true) => Long.worker p q d
  | .start .full => Wrap.worker (.ref .sum) (.ref .cap) (.ref .wrapped) fullWrap
  | .loop d (.step b) => Wrap.worker (.ref .sum) (.ref .cap) (.ref .wrapped) (sparseWrap (d := d) (b := b))
  | _ => fun _ _ _ => none

end Rotate

end Vive.Core.Reference.Library.WordDeque
