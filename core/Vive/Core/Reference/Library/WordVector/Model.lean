-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.Reference.State
import Vive.Core.Reference.Library.Adapter.Parameters

/-! The public word vector denotes its live words in order and a
    backing capacity. Spare cells are outside the live prefix. -/
namespace Vive.Core.Reference.Library.WordVector

structure Buffer where
  cap : Nat
  items : Array UInt64
  deriving Repr, DecidableEq

namespace Buffer
variable {v : Buffer}

def len (v : Buffer) := v.items.size

structure Valid (v : Buffer) : Prop where
  bound : v.len ≤ v.cap
  fits : v.cap < 2^64

theorem Valid.length (h : v.Valid) : v.len < 2^64 := Nat.lt_of_le_of_lt h.bound h.fits

def empty (cap : Nat) : Buffer := ⟨cap,#[]⟩
theorem Valid.empty (fit : n < 2^64) : (Buffer.empty n).Valid := ⟨Nat.zero_le _,fit⟩

def data (v : Buffer) := v.items.map Value.word
def owner (v : Buffer) := Value.buffer v.cap v.data
def view (v : Buffer) := Value.reference v.owner
def disposed (v : Buffer) (m : Memory) := {m with held := m.held-v.cap}

@[simp] theorem data_size (v : Buffer) : v.data.size = v.len := Array.size_map ..

theorem release (v : Buffer) (m : Memory) : Reference.release v.owner m = v.disposed m := by
  have words (xs : List UInt64) (state : Memory) :
      (xs.map Value.word).foldr (fun v m => Reference.release v m) state = state := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons,List.foldr_cons,ih,Reference.release]
  rw [owner,Reference.release,←Array.foldr_toList,data,Array.toList_map,words]; rfl

def position (v : Buffer) (k : UInt64) := v.items.toList.findIdx (· == k)
def found (v : Buffer) (k : UInt64) := decide (v.position k < v.len)

theorem position_le (v : Buffer) (k : UInt64) : v.position k ≤ v.len := by
  simpa [position,len] using List.findIdx_le_length (xs := v.items.toList) (p := (· == k))

theorem earlier (v : Buffer) (h : i < v.position k) : v.items[i]? ≠ some k := by
  have lt : i < v.items.size := Nat.lt_of_lt_of_le h (v.position_le k)
  have ne := List.not_of_lt_findIdx (xs := v.items.toList) (p := (· == k)) h
  simpa [getElem?_pos v.items i lt] using ne

theorem match_at (v : Buffer) (h : v.position k < v.len) : v.items[v.position k]? = some k := by
  have lt : v.items.toList.findIdx (· == k) < v.items.toList.length := by simpa [len,position] using h
  have hit := List.findIdx_getElem (w := lt)
  rw [getElem?_pos v.items _ h]
  simpa [position] using hit

theorem contains (v : Buffer) (k : UInt64) : v.found k ↔ k ∈ v.items := by
  rw [Array.mem_iff_getElem?]
  constructor
  · exact fun h => ⟨_,v.match_at (of_decide_eq_true h)⟩
  · rintro ⟨i,hit⟩
    have lt : i < v.len := (Array.getElem?_eq_some_iff.mp hit).choose
    have bound : v.position k ≤ i := by
      by_cases early : i < v.position k
      · exact (v.earlier early hit).elim
      · omega
    exact decide_eq_true (Nat.lt_of_le_of_lt bound lt)

theorem first (v : Buffer) (k : UInt64) (h : v.found k) :
    v.items[v.position k]? = some k ∧ ∀ i < v.position k, v.items[i]? ≠ some k :=
  ⟨v.match_at (of_decide_eq_true h),fun _ e => v.earlier e⟩

end Buffer

structure Request where
  vec : Buffer
  valid : vec.Valid
  a : UInt64
  b : UInt64
  policy : RunPolicy
  mem : Memory

def formals (shared : Bool) (arity : Nat) :=
  let ty := Ty.buf .word
  Adapter.formals (if shared then Ty.ref ty else ty) arity

def Shape (p : CheckedProc) (shared : Bool) (arity : Nat) :=
  p.decl.args.map (fun s => (s.ty,s.live)) = formals shared arity

instance (p : CheckedProc) (s : Bool) (arity : Nat) : Decidable (Shape p s arity) :=
  inferInstanceAs (Decidable (_ = _))

end Vive.Core.Reference.Library.WordVector
