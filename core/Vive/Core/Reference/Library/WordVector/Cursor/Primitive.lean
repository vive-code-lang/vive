-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Cursor.Buffer

/-! A cursor retains the original backing, a kept word prefix, a gap
    and the remaining words. Each primitive updates the exact frame. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Cursor

variable {v : Buffer} {f : Slots} {xs : List UInt64}
def state (v : Buffer) (h : Nat) (xs : List UInt64) : Compaction Value := ⟨v.data,h,xs.map Value.word⟩
def live (v : Buffer) (h : Nat) (xs : List UInt64) := Value.compact v.cap (state v h xs)
def start (v : Buffer) (i : Nat) := live (v.front i) 0 (v.tail i)

private theorem start_eq (v : Buffer) (i : Nat) : Value.compact v.cap (Compaction.startAt v.data i) = start v i := by
  simp [start,live,state,Compaction.startAt,Buffer.data,Buffer.front,Buffer.tail,←List.map_take,←List.map_drop]

theorem begin_ (src : liveAt f i = .ok v.owner) (arg : readArg f a = .ok n) :
    runOp policy f m (.compactOpen j i a) =
      .ok (if n.toNat ≤ v.len then ⟨true,(f.set! i none).set! j (some (start v n.toNat)),m⟩ else ⟨false,f,m⟩) := by
  have h : Buffer.Holds f i v := .inl src
  simp only [runOp,h.capacity,arg,Buffer.data_size,start_eq,bind,Except.bind,pure,Except.pure]
  by_cases yes : n.toNat ≤ v.len
  · simp [yes,Nat.not_lt.mpr yes]
  · simp [yes,Nat.lt_of_not_ge yes]

theorem take (src : liveAt f i = .ok (live v h (x::xs))) :
    runOp policy f m (.compactNext i j) =
      .ok ⟨true,(f.set! i (some (live v (h+1) xs))).set! j (some (.word x)),m⟩ := by
  rw [runOp]
  change ((liveAt f i >>= _) >>= _) = _
  rw [src]; rfl

theorem end_ (src : liveAt f i = .ok (live v h [])) :
    runOp policy f m (.compactNext i j) = .ok ⟨false,f,m⟩ := by
  rw [runOp]
  change ((liveAt f i >>= _) >>= _) = _
  rw [src]; rfl

theorem keep (src : liveAt f i = .ok (live v (h+1) xs)) (item : liveAt f j = .ok (.word x)) :
    runOp policy f m (.compactKeep i j) = .ok ⟨true,(f.set! i (some (live (v.push x) h xs))).set! j none,m⟩ := by
  rw [runOp]
  change ((liveAt f i >>= _) >>= _) = _
  rw [src]
  simp [item,Compaction.keep,state,live,Buffer.data,Buffer.push,bind,Except.bind,pure,Except.pure]

private theorem finished (v : Buffer) (h : Nat) (xs : List UInt64) :
    (state v h xs).finish = (v.extend xs).data := by
  simp [state,Compaction.finish,Compaction.contents,Buffer.extend,Buffer.data]

theorem close (src : liveAt f i = .ok (live v h xs)) :
    runOp policy f m (.compactClose j i) =
      .ok (if h = 0 ∨ xs = [] then ⟨true,(f.set! i none).set! j (some (v.extend xs).owner),m⟩ else ⟨false,f,m⟩) := by
  have size : (state v h xs).pending.size = xs.length := by rw [Compaction.pending_size]; simp [state]
  rw [runOp]
  change ((liveAt f i >>= _) >>= _) = _
  rw [src]
  simp only [live,Compaction.close,size,show (state v h xs).holes = h from rfl,finished,
    List.length_eq_zero_iff,bind,Except.bind,pure,Except.pure]
  by_cases open_ : h = 0 ∨ xs = [] <;> simp only [open_,↓reduceIte]; rfl

theorem settle (src : liveAt f i = .ok (live v h [])) :
    runOp policy f m (.compactClose j i) = .ok ⟨true,(f.set! i none).set! j (some v.owner),m⟩ := by
  rw [close src,if_pos (.inr rfl),Buffer.extend_nil]

end Cursor

end Vive.Core.Reference.Library.WordVector
