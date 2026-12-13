-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Assignment
import Vive.Core.Native.ObjectC.Window

namespace Vive.Core.Native.ObjectC
open Reference Reference.ObjectCodec
open C.Objects (View Inputs Assignment Exit)
open ScalarC (Homes)
open C.Scalar (Place)

/-- Complete loans retain the physical descriptor. An element slice
    keeps its source cells and both indices. `Certificate.lent`
    identifies the published address with the incoming address. -/
inductive Descriptor : Value → View → Prop where
  | span {cells : Subarray UInt64} (extent : cells.size = v.length.toNat) : Descriptor (.span cells) v
  | window : Descriptor (.byteView (logical v)) v
  | slice (extent : hi-lo = v.length.toNat) : Descriptor (.slice xs lo hi) v

/-- An exterior value published by a recovered object statement.
    Structure assignment is observed through its initialized members.
    The temporary may contain arbitrary padding. -/
inductive Published : Op → Value → Assignment Value → Prop where
  | whole (src : Descriptor x v) : Published (.reborrow d a) x (.descriptor v)
  | filled : Published (.fill d a n) (.record xs) (.array xs)
  | window : Published (.view d a o n l) (.byteView (logical v)) (.descriptor v)
  | projected : Published (.project d a i pr) (.byteView (logical v)) (.descriptor v)
  | loaded (width : bytes.size = s.layout.size) (value : Stored bytes s 0 x) :
      Published (.read d a i s) x (.inline bytes)

/-- Agreement includes the complete region table, the branch, the
    destination home and the logical payload of the C assignment. -/
inductive Matches (h : Homes) (yes no : String) (slots : Slots) (m : Memory) :
    Op → Effect → Exit Value → Prop where
  | refused : Matches h yes no slots m op ⟨false,slots,m⟩ (C.Objects.refuse m.regions no)
  | publish (place : h.place op.destination = some p) (item : Published op x c) :
      Matches h yes no slots m op ⟨true,slots.set! op.destination (some x),m⟩ (C.Objects.assign m.regions yes p c)
  | store : Matches h yes no slots m (.write dst idx src s)
      ⟨true,slots,{m with regions := m.regions.set! region bytes}⟩ (C.Objects.save m.regions yes region bytes)

variable {h : Homes} {env : Inputs Value} {slots : Slots} {m : Memory}
variable {ref : Effect} {native : Exit Value}

theorem Matches.status (r : Matches h yes no slots m op ref native) :
    native.ok = ref.ok ∧ native.target = (if ref.ok then yes else no) := by cases r <;> exact ⟨rfl,rfl⟩

theorem Matches.storage (r : Matches h yes no slots m op ref native) :
    native.regions = ref.mem.regions := by cases r <;> rfl

theorem Matches.rejection (r : Matches h yes no slots m op ref native) (refused : native.ok = false) :
    native = C.Objects.refuse m.regions no ∧ ref = ⟨false,slots,m⟩ := by
  cases r <;> first | contradiction | exact ⟨rfl,rfl⟩

theorem Matches.published (r : Matches h yes no slots m op ref native) (sent : native.publish = some (p,data)) :
    ∃ x, h.place op.destination = some p ∧ Published op x data ∧ ref = ⟨true,slots.set! op.destination (some x),m⟩ := by
  cases r with
  | publish dst item => cases sent; exact ⟨_,dst,item,rfl⟩
  | refused | store => contradiction

structure WordAt (h : Homes) (env : Inputs Value) (slots : Slots) (a : Arg) (n : UInt64) : Prop where
  word : readArg slots a = .ok n
  native : (h.arg a).bind env.word = some n

structure ViewAt (h : Homes) (env : Inputs Value) (slots : Slots) (a : Nat) (v : View) : Prop where
  descriptor : readByteView slots a = .ok (logical v)
  native : (h.place a).bind env.descriptor = some v

def SourceAt (env : Inputs Value) (slots : Slots) (i : Nat) (p : Place) (s : ObjectShape) :=
  ∃ val, liveAt slots i = .ok val ∧ Incoming env p s val

/-- At a whole loan the descriptor operand denotes the source range.
    For resident storage it starts at the first live element (unread
    for a cursor), with a null address for an empty new slice.
    An out-of-range write refuses before evaluating the value. -/
inductive Operands (h : Homes) (env : Inputs Value) (slots : Slots) (m : Memory) : Op → Prop where
  | whole (ref : liveAt slots src = .ok x) (input : (h.place src).bind env.descriptor = some v) (source : Descriptor x.whole v) :
      Operands h env slots m (.reborrow dst src)
  | fill (ref : liveAt slots src = .ok x) (input : (h.place src).bind env.element = some x) :
      Operands h env slots m (.fill dst src n)
  | window (src : ViewAt h env slots a v) (start : WordAt h env slots off first) (length : WordAt h env slots n count)
      (backing : Interleaving.valid m (Interleaving.Objects.scale (logical v) l.parentStride))
      (aligned : l.byElement = false → (env.address v.region).toNat % l.layout.alignment = 0)
      (address : (env.address v.region).toNat+v.start.toNat+v.length.toNat*l.parentStride ≤ 2^64) :
      Operands h env slots m (.view dst a off n l)
  | project (src : ViewAt h env slots a v) (index : WordAt h env slots idx i) (extent : Resident m v pr.parent.layout.size) :
      Operands h env slots m (.project dst a idx pr)
  | read (src : ViewAt h env slots a v) (index : WordAt h env slots idx i) (extent : Resident m v s.layout.size) :
      Operands h env slots m (.read dst a idx s)
  | write (dst : ViewAt h env slots a v) (index : WordAt h env slots idx i) (extent : Resident m v s.layout.size)
      (source : ∀ p, i < v.length → h.place src = some p → SourceAt env slots src p s) :
      Operands h env slots m (.write a idx src s)

def Paired (policy : RunPolicy) (h : Homes) (yes no : String) (slots : Slots) (m : Memory)
    (op : Op) (result : Option (Exit Value)) :=
  ∃ ref native, runOp policy slots m (.object op) = .ok ref ∧ result = some native ∧ Matches h yes no slots m op ref native

end Vive.Core.Native.ObjectC
