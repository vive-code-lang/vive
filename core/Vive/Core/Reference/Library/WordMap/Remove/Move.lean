-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Content
import Vive.Core.Reference.Library.WordMap.Storage

/-! Move one occupied bucket into a vacancy of the same backing.
    The physical location changes while count and contents stay fixed. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Table
variable {t : Table K} {x : Pair K} {i j : Nat}

def move (t : Table K) (src dst : Nat) (x : Pair K) := (t.put src none).put dst x
@[simp] theorem move_width (t : Table K) (i j x) : (t.move i j x).width = t.width := by simp [move]
theorem moved (lt : j < t.width) : (t.move i j x).at? j = some x := put_hit (by simpa)
theorem moved_from (ne : i ≠ j) (lt : i < t.width) : (t.move i j x).at? i = none := by
  rw [move,put_ne ne.symm,put_hit lt]
theorem moved_ne (a : i ≠ k) (b : j ≠ k) : (t.move i j x).at? k = t.at? k := by
  rw [move,put_ne b,put_ne a]

theorem different (hit : t.at? i = some x) (free : t.at? j = none) : i ≠ j := by
  rintro rfl; rw [hit] at free; contradiction

theorem move_len (hit : t.at? i = some x) (dest : j < t.width) (free : t.at? j = none) :
    (t.move i j x).len = t.len := by
  have vacant : (t.put i none).at? j = none := by rw [put_ne (different hit free),free]
  rw [move,insert_len (by simpa) vacant]
  exact erase_len hit

theorem Unique.shift [DecidableEq K] (u : t.Unique) (hit : t.at? i = some x) (lt : j < t.width) :
    (t.move i j x).Unique := by
  apply (u.erase i).write (x := x) (by simpa)
  intro k v e
  exact ((missing ..).mp (u.remove hit) k v e).elim

theorem Unique.preserved [DecidableEq K] (u : t.Unique) (hit : t.at? i = some x) (lt : j < t.width)
    (free : t.at? j = none) (k : K) : (t.move i j x).get k = t.get k := by
  have r := u.shift hit lt
  by_cases same : k = x.key
  · subst k
    have new_ := stored (k := x.key) (v := x.value) r (moved (x := x) lt)
    exact new_.trans (stored u hit).symm
  · have vacant : (t.put i none).at? j = none := by rw [put_ne (different hit free),free]
    have eq := unaffected (k := k) (val := some x) (u.erase i) r (by simpa) (by simp [vacant])
      (fun _ hit => same (congrArg Pair.key (Option.some.inj hit.symm)))
    rw [u.removed hit,if_neg same] at eq
    exact eq

variable [KeyForm K] {read : Pair K → Value}

theorem move_storage (hit : t.at? i = some x) (lt : j < t.width) (free : t.at? j = none) :
    (t.move i j x).storage read = .indexed t.len (((t.buckets read).set! i none).set! j (x.record read)) := by
  rw [storage,move_len hit lt free,move,put_buckets,put_buckets]
  rfl

theorem smove_self (store : liveAt s a = .ok (t.storage read))
    (from_ : readArg s src = .ok i.toUInt64) (dest : readArg s dst = .ok j.toUInt64)
    (fit : t.width < 2^64) (hit : t.at? i = some x) (lt : j < t.width) (hole : t.at? j = none) :
    runOp policy s m (.smove a src a dst) = .ok ⟨true,s.set! a ((t.move i j x).storage read),m⟩ := by
  rw [move_storage hit lt hole]
  simp only [runOp,indexed store,from_,dest,UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (inside hit) fit),
    UInt64.toNat_ofNat_of_lt' (Nat.lt_trans lt fit),occupied hit,vacant lt hole,beq_self_eq_true,↓reduceIte,
    bind,Except.bind,pure,Except.pure]; rfl

end Table

end Vive.Core.Reference.Library.WordMap
