-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Objects.Fields
import ViveProofs.Libraries.IndexedSort.Keys.Order

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library

namespace Keys

@[simp] theorem packed_index (s : Bank) (bound : i < (packed n s).size) : (packed n s)[i] = s i := by
  simp [packed]

theorem packed_at {s : Bank} (room : i < n) : (packed n s)[i]! = s i := by
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,room]

theorem packed_set (s : Bank) (i : Nat) (v) : (packed n s).set! i v = packed n (s.set i v) := by
  rw [Array.set!_eq_setIfInBounds]
  apply Array.ext
  · simp
  intro j hi hj
  have room : j < n := by simpa using hj
  suffices eq : ((packed n s).setIfInBounds i v)[j]? = (packed n (s.set i v))[j]? by
    simpa only [getElem?_pos ((packed n s).setIfInBounds i v) j hi,getElem?_pos (packed n (s.set i v)) j hj,
      Option.some.injEq] using eq
  rw [packed_get _ room]
  by_cases same : i = j
  · subst j; simp [Bank.set,room]
  · simp [Bank.set,room,same]

theorem pair_bank (x y : Value) (r : UInt64) (n : Nat) :
    pair x y r ++ Array.replicate n none = packed (n+3) (Words.bank x y r) := by
  apply Array.ext
  · simp [pair]; omega
  intro i hi hj
  have room : i < n+3 := by simpa using hj
  suffices eq : (pair x y r ++ Array.replicate n none)[i]? = (packed (n+3) (Words.bank x y r))[i]? by
    simpa only [getElem?_pos (pair x y r ++ Array.replicate n none) i hi,
      getElem?_pos (packed (n+3) (Words.bank x y r)) i hj,Option.some.injEq] using eq
  rw [packed_get _ room]
  by_cases base : i < 3
  · rw [Array.getElem?_append_left (by exact base)]
    have choices : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases choices with rfl|rfl|rfl <;> rfl
  · rw [Array.getElem?_append_right (by change 3 ≤ i; omega)]
    simp [pair,Words.bank,Bank.set,Bank.put,Bank.empty,show 0 ≠ i by omega,show 1 ≠ i by omega,show 2 ≠ i by omega,
      show i-3 < n by omega]

theorem pair_prefix (x y : Value) (r : UInt64) (n : Nat) :
    Prefix (pair x y r) (packed (n+3) (Words.bank x y r)) := by
  rw [←pair_bank]
  simp [Prefix]

variable {idx : Nat}

def Present (value : Value) (i : Nat) := ∃ fields, value = .record fields ∧ fields[i]? = some (Field value i)

theorem field_get (loaded : Objects.Window.Loaded (.product align fs) v) (hit : fs[idx]? = some shape) :
    Present v idx ∧ Objects.Window.Loaded shape (Field v idx) := by
  obtain ⟨items,x,rfl,slot,read⟩ := loaded.field hit
  simp only [Field,slot,Option.getD_some]
  exact ⟨⟨items,rfl,by simp [Field,slot]⟩,read⟩

theorem Present.read (h : Present v i) (slot : (packed n b)[j]? = some (ref v)) :
    readPlace (packed n b) j ⟨true,[i]⟩ = .ok (Field v i) := by
  obtain ⟨fs,eq,hit⟩ := h
  subst v
  simp [readPlace,readRoot,liveAt,slot,ref,readFields,bind,pure,Except.bind,Except.pure,hit]

theorem take (site : q.code[pc]? = some (.step (.borrow dst src ⟨true,[idx]⟩) yes no))
    (live : Present x idx) (from_ : (packed n b)[src]? = some (ref x))
    (rest : At p pol q n yes m (b.set dst (ref (Field x idx))) P) : At p pol q n pc m b P := by
  refine At.borrow site (Field x idx) ?_ rest
  simp [runOp,live.read from_,bind,pure,Except.bind,Except.pure,ref,packed_set,-Array.set!_eq_setIfInBounds]

theorem third (n : Nat) (x y : Value) (tag : UInt64) :
    readArg (packed (n+3) (Words.bank x y tag)) (.reg 2) = .ok tag := by
  simp [readArg,liveAt,packed_get _ (show 2<n+3 by omega),Words.bank,Bank.set,Bank.put,bind,Except.bind,pure,Except.pure]

end Keys

end ViveProofs.Libraries.IndexedSort
