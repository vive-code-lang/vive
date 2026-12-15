-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IndexedBuffer
import Vive.Core.Reference.Primitive.Frame

/-! Concrete buffer and byte transitions of the interpreter in `Primitive.Eval`.
    `Primitive.Frame` gives the general slot and allocation guarantees. -/
namespace Vive.Core.Reference

/-- Taking the last live item transfers it unchanged, shortens the buffer
    by one and preserves memory accounting. The empty case takes the refusal
    edge even when the buffer has spare capacity. -/
theorem take_buffer (held : liveAt slots buf = .ok (.buffer cap cells)) :
    runOp policy slots mem (.take buf elem) =
      match cells.back? with
      | some v => .ok ⟨true, (slots.set! buf (some (.buffer cap cells.pop))).set! elem (some v), mem⟩
      | none => .ok ⟨false, slots, mem⟩ := by
  have read : readBuffer slots buf = .ok (cap, cells) := by
    simp [readBuffer, held, bind, Except.bind, pure, Except.pure]
  cases last : cells.back? <;>
    simp [runOp, read, last, bind, Except.bind, pure, Except.pure]

/-- The source is copied between the original prefix and suffix. Any invalid
    extent returns the original slots and neither outcome changes memory. -/
theorem copyFromSlice_at (root : liveAt slots buf = .ok (.buffer cap live))
    (view : liveAt slots src = .ok (.slice cells lo hi))
    (start : readArg slots first = .ok a) (stopAt : readArg slots stop = .ok b) :
    runOp policy slots mem (.copyFromSlice buf first stop src) =
      if a.toNat ≤ b.toNat ∧ b.toNat ≤ live.size ∧ b.toNat - a.toNat = (cells.toSubarray lo hi).size then
        .ok ⟨true, slots.set! buf (some (.buffer cap (live.extract 0 a.toNat ++
          (IndexedBuffer.materialize (cells.toSubarray lo hi)) ++ live.extract b.toNat live.size))), mem⟩
      else .ok ⟨false, slots, mem⟩ := by
  have dest : readBuffer slots buf = .ok (cap, live) := by
    simp [readBuffer, root, bind, Except.bind, pure, Except.pure]
  have source : readSlice slots src = .ok (cells.toSubarray lo hi) := by
    simp [readSlice, view, bind, Except.bind, pure, Except.pure]
  by_cases fits : a.toNat ≤ b.toNat ∧ b.toNat ≤ live.size ∧ b.toNat - a.toNat = (cells.toSubarray lo hi).size <;>
    simp [runOp, dest, start, stopAt, source, IndexedBuffer.copyFromSlice, fits, bind, Except.bind, pure, Except.pure]

/-- Copying the seed has no allocation effects. The whole interval
    must fit before any part of the live prefix changes. -/
theorem fillRange_at (root : readBuffer slots buf = .ok (cap,live))
    (start : (first : Option Arg).mapM (readArg slots) = .ok a)
    (stopAt : readArg slots stop = .ok b) (seed : liveAt slots src = .ok v) :
    runOp policy slots mem (.fillRange buf first stop src) =
      match IndexedBuffer.fillRange live cap (a.map UInt64.toNat) b.toNat v with
      | some next => .ok ⟨true,slots.set! buf (some (.buffer cap next)),mem⟩
      | none => .ok ⟨false,slots,mem⟩ := by
  cases filled : IndexedBuffer.fillRange live cap (a.map UInt64.toNat) b.toNat v <;>
    simp [runOp,root,start,stopAt,seed,filled,bind,Except.bind,pure,Except.pure]

/-- Reversal changes only the buffer slot. Refusal preserves the whole frame
    and both outcomes preserve allocator state. -/
theorem reverseRange_at (root : liveAt slots buf = .ok (.buffer cap live))
    (start : readArg slots first = .ok a) (length : readArg slots count = .ok n) :
    runOp policy slots mem (.reverseRange buf first count) =
      match IndexedBuffer.reverseRange live a.toNat n.toNat with
      | some updated => .ok ⟨true, slots.set! buf (some (.buffer cap updated)), mem⟩
      | none => .ok ⟨false, slots, mem⟩ := by
  have dest : readBuffer slots buf = .ok (cap, live) := by
    simp [readBuffer, root, bind, Except.bind, pure, Except.pure]
  cases found : IndexedBuffer.reverseRange live a.toNat n.toNat <;>
    simp [runOp, dest, start, length, found, bind, Except.bind, pure, Except.pure]

/-- A successful put appends the complete resident and consumes its slot.
    Capacity refusal preserves both slots and the allocator history. -/
theorem put_at (root : liveAt slots buf = .ok (.buffer cap live))
    (item : liveAt slots elem = .ok value) :
    runOp policy slots mem (.put buf elem) =
      if live.size < cap then
        .ok ⟨true, (slots.set! elem none).set! buf (some (.buffer cap (live.push value))), mem⟩
      else .ok ⟨false, slots, mem⟩ := by
  have dest : readBuffer slots buf = .ok (cap, live) := by
    simp [readBuffer, root, bind, Except.bind, pure, Except.pure]
  by_cases room : live.size < cap
  · simp [runOp, dest, item, room, Nat.not_le_of_lt room, bind, Except.bind, pure, Except.pure]
  · simp [runOp, dest, room, Nat.le_of_not_gt room, bind, Except.bind, pure, Except.pure]

/-- A borrowed run appends to one destination slot only. A capacity refusal preserves
    the complete incoming frame. Neither outcome takes an allocator step. -/
theorem appendSlice_at (root : liveAt slots buf = .ok (.buffer cap live))
    (view : liveAt slots src = .ok (.slice cells lo hi)) :
    runOp policy slots mem (.appendSlice buf src) =
      if live.size + (cells.toSubarray lo hi).size ≤ cap then
        .ok ⟨true, slots.set! buf (some (.buffer cap (live ++ (IndexedBuffer.materialize (cells.toSubarray lo hi))))), mem⟩
      else .ok ⟨false, slots, mem⟩ := by
  have dest : readBuffer slots buf = .ok (cap, live) := by
    simp [readBuffer, root, bind, Except.bind, pure, Except.pure]
  have source : readSlice slots src = .ok (cells.toSubarray lo hi) := by
    simp [readSlice, view, bind, Except.bind, pure, Except.pure]
  by_cases fits : live.size + (cells.toSubarray lo hi).size ≤ cap <;>
    simp [runOp, dest, source, IndexedBuffer.appendSlice, fits, bind, Except.bind, pure, Except.pure]

/-- Exchanging one initialized element moves both complete values and leaves the
    allocation history and every other part of the machine memory unchanged. -/
theorem exchange_buffer_at (root : liveAt slots buf = .ok (.buffer cap cells))
    (atIndex : readArg slots index = .ok i) (incoming : liveAt slots elem = .ok item) :
    runOp policy slots mem (.exchange buf index elem) =
      match IndexedBuffer.exchange cells i.toNat item with
      | none => .ok ⟨false, slots, mem⟩
      | some (updated, old) => .ok ⟨true, (slots.set! buf (some (.buffer cap updated))).set! elem old, mem⟩ := by
  simp only [runOp,readBuffer,root,atIndex,incoming,bind,pure,Except.bind,Except.pure]
  cases h : IndexedBuffer.exchange cells i.toNat item with
  | none => rfl
  | some pair => cases pair; rfl

/-- A buffer swap exchanges two initialized positions and uses no allocator
    state. If either index is outside the backing, the original frame returns. -/
theorem swap_buffer_at (root : liveAt slots buf = .ok (.buffer cap cells))
    (leftAt : readArg slots left = .ok i) (rightAt : readArg slots right = .ok j) :
    runOp policy slots mem (.swap buf left right) =
      match IndexedBuffer.swap cells i.toNat j.toNat with
      | none => .ok ⟨false, slots, mem⟩
      | some updated => .ok ⟨true, slots.set! buf (some (.buffer cap updated)), mem⟩ := by
  simp only [runOp,readBuffer,root,leftAt,rightAt,bind,pure,Except.bind,Except.pure]
  cases IndexedBuffer.swap cells i.toNat j.toNat <;> rfl

/-- Opening changes custody and metadata only. A refused position preserves
    the complete incoming frame and allocator state. -/
theorem compactOpen_at (policy : RunPolicy) (slots : Slots) (mem : Memory)
    (src dst cap : Nat) (cells : Array Value) (start : Arg) (position : UInt64)
    (live : liveAt slots src = .ok (.buffer cap cells))
    (read : readArg slots start = .ok position) :
    runOp policy slots mem (.compactOpen dst src start) =
      if position.toNat ≤ cells.size then
        .ok ⟨true, (slots.set! src none).set! dst
          (some (.compact cap (.startAt cells position.toNat))), mem⟩
      else .ok ⟨false, slots, mem⟩ := by
  have buffer : readBuffer slots src = .ok (cap, cells) := by
    simp [readBuffer, live, bind, Except.bind, pure, Except.pure]
  by_cases inside : position.toNat ≤ cells.size
  · simp [runOp, buffer, read, inside, Nat.not_lt_of_ge inside, bind, Except.bind, pure, Except.pure]
  · simp [runOp, buffer, read, inside, Nat.lt_of_not_ge inside, bind, Except.bind, pure, Except.pure]

theorem literalByteLoad (policy : RunPolicy) (slots : Slots) (mem : Memory)
    (pos dst : Nat) (view : ByteView) (live : liveAt slots pos = .ok (.byteView view))
    (layout : ByteLayout) (offset : UInt64) :
    ∃ value : UInt64, runOp policy slots mem (.byteLoad dst pos (.lit offset) layout) =
      if offset.toNat + layout.bytes ≤ view.length then
        .ok ⟨true, slots.set! dst (.some (.word value)), mem⟩ else .ok ⟨false, slots, mem⟩ := by
  refine ⟨view.wordAt mem offset.toNat layout, ?_⟩
  have source : readByteView slots pos = .ok view := by
    simp [readByteView, live, bind, Except.bind, pure, Except.pure]
  by_cases fits : offset.toNat + layout.bytes ≤ view.length
  · simp [runOp, source, readArg, fits, Nat.not_lt_of_ge fits, bind, Except.bind, pure, Except.pure]
  · simp [runOp, source, readArg, fits, Nat.lt_of_not_ge fits, bind, Except.bind, pure, Except.pure]

/-- A failed constant extent takes the ordinary refusal with the incoming
    slots and memory. In particular, an earlier write remains observable. -/
theorem literalByteRefusal (policy : RunPolicy) (slots : Slots) (mem : Memory)
    (pos dst : Nat) (view : ByteView) (live : liveAt slots pos = .ok (.byteView view))
    (layout : ByteLayout) (offset len : UInt64) (length : view.length = len.toNat)
    (short : ¬ ∃ stop, layout.literalEnd? offset = some stop ∧ stop ≤ len) :
    runOp policy slots mem (.byteLoad dst pos (.lit offset) layout) = .ok ⟨false, slots, mem⟩ ∧
    ∀ arg value, readArg slots arg = .ok value →
      runOp policy slots mem (.byteStore pos (.lit offset) arg layout) = .ok ⟨false, slots, mem⟩ := by
  have past : view.length < offset.toNat + layout.bytes := by
    rw [length]
    exact Nat.lt_of_not_ge (fun fits => short ((layout.literalEnd?_fits offset len).2 fits))
  have source : readByteView slots pos = .ok view := by
    simp [readByteView, live, bind, Except.bind, pure, Except.pure]
  have index : readArg slots (.lit offset) = .ok offset := rfl
  constructor
  · simp [runOp, source, index, bind, Except.bind, pure, Except.pure, past]
  · intro arg value read
    simp [runOp, source, index, read, bind, Except.bind, pure, Except.pure, Nat.not_le.mpr past]

/-- A refused octet field read keeps both the owner and destination state. -/
theorem octetLoad_refuses_past_slice (policy : RunPolicy) (slots : Slots) (mem : Memory)
    (dst src first stop : Nat) (cells : Array Value) (offset : UInt64) (layout : ByteLayout)
    (live : liveAt slots src = .ok (.slice cells first stop))
    (past : offset.toNat + layout.bytes > stop - first) :
    runOp policy slots mem (.octetLoad dst src (.lit offset) layout) = .ok ⟨false, slots, mem⟩ := by
  simp [runOp, live, readArg, past, bind, Except.bind, pure, Except.pure]

/-- Every result is inside the borrowed interval and selects the requested value. -/
theorem octetSearch_hit (hit : octetSearchIndex cells first stop needle reverse = some i) :
    i < stop - first ∧ cells[first+i]? = some (.octet needle) := by
  rw [octetSearchIndex,IndexedBuffer.findIndex?_eq,← List.range_eq_range'] at hit
  have member := List.mem_of_find?_eq_some hit
  have matched := List.find?_some hit
  constructor
  · cases reverse <;> simpa using member
  · split at matched <;> simp_all

/-- An absent octet leaves the destination, borrowed source and memory untouched. -/
theorem octetFind_absent (policy : RunPolicy) (slots : Slots) (mem : Memory)
    (dst src j first stop : Nat) (cells : Array Value) (needle : UInt8) (reverse : Bool)
    (view : liveAt slots src = .ok (.slice cells first stop))
    (value : liveAt slots j = .ok (.octet needle))
    (absent : octetSearchIndex cells first stop needle reverse = none) :
    runOp policy slots mem (.octetFind dst src j reverse) = .ok ⟨false, slots, mem⟩ := by
  simp [runOp, view, value, absent, bind, Except.bind, pure, Except.pure]

end Vive.Core.Reference
