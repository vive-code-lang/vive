-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Dedup.Compact.Scheme

/-! Matching the cursor slots ensures a successful compact_keep
    consumes exactly the pending word and a skipped duplicate
    leaves the kept prefix intact. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Dedup
open Adapter

namespace Compact

variable {f : Frame}
private def both (c : State) (w : Slot) (f : Frame) (i j) := (f.set! i (obj c)).set! j w

private theorem position (x : Input (.start true)) : pos x.val.r < x.val.r.vec.len :=
  (partition _ (located _ x.property.2)).1

private theorem openAt (x : Input (.start true)) (src : f.object? i = some (.atom .original))
    (arg : f.number? a = some (.ref .cut)) :
    runOp policy ((env x).slots f) m (.compactOpen j i a) =
      .ok ⟨true,(env x).slots ((f.set! i .vacant).set! j (obj .opened)),m⟩ := by
  have source : liveAt ((env x).slots f) i = .ok x.val.r.vec.owner := (env x).held src
  have cut : readArg ((env x).slots f) a = .ok (pos x.val.r).toUInt64 := (env x).arg arg
  have ok := position x
  rw [Cursor.begin_ source cut,UInt64.toNat_ofNat_of_lt' (Nat.lt_trans ok x.val.r.valid.length),
    if_pos (Nat.le_of_lt ok),Env.put,Env.put]; rfl

private theorem initial (x : Input (.start true)) (src : f.object? i = some (.atom .opened)) :
    runOp policy ((env x).slots f) m (.compactNext i j) =
      .ok ⟨true,(env x).slots (both .live (reg .prior) f i j),m⟩ := by
  have opened : liveAt ((env x).slots f) i = .ok (Cursor.start x.val.r.vec (pos x.val.r)) := (env x).held src
  rw [Cursor.start,Buffer.tail_live (position x)] at opened
  rw [Cursor.take opened,both,Env.put,Env.put]
  have cur := congrArg Point.cursor x.property.1
  have val := congrArg Point.prior x.property.1
  change _ = Except.ok (Reference.Effect.mk true ((((env x).slots f).set! i (some x.val.cursor)).set! j (word x.val.prior)) m)
  rw [cur,val]; rfl

private theorem more (x : Input (.loop fl e)) (src : f.object? i = some (.atom .live)) :
    runOp policy ((env x).slots f) m (.compactNext i j) =
      .ok ⟨decide (e ≠ .stop),(env x).slots (if e = .stop then f else both .skipped (reg .candidate) f i j),m⟩ := by
  have open_ : liveAt ((env x).slots f) i = .ok (Cursor.live x.val.kept (x.val.holes+1) x.val.rest) := (env x).held src
  have h : x.val.event = e := x.property
  by_cases done : e = .stop
  · rw [Point.ends (h.trans done)] at open_
    rw [Cursor.end_ open_]
    simp [done]
  · rw [Point.has (x := x.val) (by rw [h]; exact done)] at open_
    rw [Cursor.take open_,if_neg done,decide_eq_true done,both,Env.put,Env.put]; rfl

private theorem last (x : Input (.loop fl .stop)) (src : f.object? i = some (.atom .live))
    (it : f[j]? = some (reg .prior)) :
    runOp policy ((env x).slots f) m (.compactKeep i j) = .ok ⟨true,(env x).slots (both .sealed .vacant f i j),m⟩ := by
  have open_ : liveAt ((env x).slots f) i = .ok (Cursor.live x.val.kept (x.val.holes+1) x.val.rest) := (env x).held src
  have word_ : liveAt ((env x).slots f) j = .ok (.word x.val.prior) := (env x).live it rfl
  rw [Point.ends x.property] at open_
  rw [Cursor.keep open_ word_,both,Env.put,Env.put]; rfl

private theorem save (x : Input k) (src : f.object? i = some (.atom .skipped)) (it : f[j]? = some (reg .prior)) :
    runOp policy ((env x).slots f) m (.compactKeep i j) = .ok ⟨true,(env x).slots (both .saved .vacant f i j),m⟩ := by
  have open_ : liveAt ((env x).slots f) i = .ok (Cursor.live x.val.kept (x.val.holes+1+1) x.val.rest.tail) := (env x).held src
  have word_ : liveAt ((env x).slots f) j = .ok (.word x.val.prior) := (env x).live it rfl
  rw [Cursor.keep open_ word_,both,Env.put,Env.put]; rfl

def primitive (k : Phase) (op : Op) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (env (k := k)) op f m) :=
  match k,op with
  | .start true,.compactOpen j i a =>
    if h : f.object? i = some (.atom .original) ∧ f.number? a = some (.ref .cut) then
      some ⟨true,(f.set! i .vacant).set! j (obj .opened),m,fun x => openAt x h.1 h.2⟩ else none
  | .start true,.compactNext i j =>
    if h : f.object? i = some (.atom .opened) then some ⟨true,both .live (reg .prior) f i j,m,fun x => initial x h⟩
    else none
  | .loop _ e,.compactNext i j =>
    if h : f.object? i = some (.atom .live) then
      some ⟨decide (e ≠ .stop),if e = .stop then f else both .skipped (reg .candidate) f i j,m,fun x => more x h⟩
    else none
  | .loop _ .stop,.compactKeep i j =>
    if h : f.object? i = some (.atom .live) ∧ f[j]? = some (reg .prior) then
      some ⟨true,both .sealed .vacant f i j,m,fun x => last x h.1 h.2⟩ else none
  | _,.compactKeep i j =>
    if h : f.object? i = some (.atom .skipped) ∧ f[j]? = some (reg .prior) then
      some ⟨true,both .saved .vacant f i j,m,fun x => save x h.1 h.2⟩ else none
  | _,op => structured? values op f m

end Compact

end Dedup

end Vive.Core.Reference.Library.WordVector
