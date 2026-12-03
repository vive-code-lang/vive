-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Pieces

namespace ViveProofs.Codes.Lookup

/-- The four literal tables used by the generated spelling lookup. -/
structure Image where
  longest : UInt64
  mask : UInt64
  names : Array UInt64
  offsets : Array UInt64
  tags : Array UInt64
  buckets : Array UInt64
  deriving DecidableEq

def hash (mask : UInt64) (xs : List UInt8) : UInt64 :=
  let first : UInt8 := xs[0]!
  let middle : UInt8 := xs[xs.length/2]!
  let last : UInt8 := xs[xs.length-1]!
  (xs.length.toUInt64 * 257 + first.toUInt64 * 131 + middle.toUInt64 * 17 + last.toUInt64) &&& mask

def compareWords (words : Array UInt64) (pos : UInt64) : List UInt64 → Option Ordering
  | [] => some .eq
  | w::rest => do
    let stored ← words[pos.toNat]?
    if w < stored then return .lt
    if stored < w then return .gt
    compareWords words (pos+1) rest

def region (t : Image) (i : Nat) : Option (UInt64 × Nat) := do
  let start := ((← t.offsets[i]?) + 7) &&& 0xfffffffffffffff8
  let len := (← t.offsets[i+1]?) - start
  return (start >>> 3, len.toNat)

def probe (t : Image) (xs : List UInt8) (index : Nat) : Option Ordering := do
  let (first,len) ← region t index
  if xs.length < len then return .lt
  if len < xs.length then return .gt
  compareWords t.names first (pieces xs)

private theorem agrees (ok : compareWords data start (w::xs) = some .eq) :
    data[start.toNat]? = some w ∧ compareWords data (start+1) xs = some .eq := by
  rw [compareWords] at ok
  cases hit : data[start.toNat]? with
  | none => rw [hit] at ok; contradiction
  | some value =>
    rw [hit] at ok
    simp only [bind,Option.bind] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i ge le
    have eq : value = w := UInt64.toNat_inj.mp (by
      change ¬ w.toNat < value.toNat at ge
      change ¬ value.toNat < w.toNat at le
      omega)
    exact ⟨by rw [eq],ok⟩

private theorem same_words (a : compareWords data start xs = some .eq)
    (b : compareWords data start ys = some .eq) (size : xs.length = ys.length) : xs = ys := by
  induction xs generalizing ys start with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨left,tail⟩ := agrees a
      obtain ⟨right,tail'⟩ := agrees b
      rw [Option.some.inj (left.symm.trans right), ih tail tail' (by simpa using size)]

private theorem exact_spelling (ok : probe t xs index = some .eq) :
    ∃ first, region t index = some (first,xs.length) ∧ compareWords t.names first (pieces xs) = some .eq := by
  unfold probe at ok
  cases bounds : region t index with
  | none => rw [bounds] at ok; contradiction
  | some p =>
    obtain ⟨pos,len⟩ := p
    rw [bounds] at ok
    simp only [bind,Option.bind] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    have same : len = xs.length := by omega
    exact ⟨pos,by rw [same],ok⟩

/-- A single physical table position can compare equal to at most one byte
    sequence, even with arbitrary offsets and partially overlapping words. -/
theorem probe_unique (a : probe t xs i = some .eq) (b : probe t ys i = some .eq) : xs = ys := by
  obtain ⟨pos,regionA,ok⟩ := exact_spelling a
  obtain ⟨_,regionB,ok'⟩ := exact_spelling b
  obtain ⟨rfl,len⟩ := Prod.mk.inj (Option.some.inj (regionA.symm.trans regionB))
  exact (pieces_iff len).mp (same_words ok ok' (by simp only [pieces_length,len]))

def search (t : Image) (xs : List UInt8) (lo hi : Nat) : Option UInt64 :=
  if lo < hi then
    let mid := (lo+hi)/2
    match probe t xs mid with
    | some .eq => t.tags[mid]?
    | some .lt => search t xs lo mid
    | some .gt => search t xs (mid+1) hi
    | none => none
  else none
termination_by hi - lo

def bucket (t : Image) (xs : List UInt8) : Option (Nat × Nat) := do
  guard (0 < xs.length && xs.length ≤ t.longest.toNat)
  let key := hash t.mask xs
  let lo ← t.buckets[key.toNat]?
  let hi ← t.buckets[(key+1).toNat]?
  return (lo.toNat,hi.toNat)

def query (t : Image) (xs : List UInt8) : Option UInt64 := do
  let (lo,hi) ← bucket t xs
  search t xs lo hi

private theorem found (got : search t xs lo hi = some v) :
    ∃ i, t.tags[i]? = some v ∧ probe t xs i = some .eq := by
  induction lo,hi using search.induct t xs with
  | case1 lo hi ok mid hit =>
    rw [search,if_pos ok] at got
    dsimp only at got
    rw [hit] at got
    exact ⟨mid,got,hit⟩
  | case2 lo hi ok mid hit ih =>
    rw [search,if_pos ok] at got
    dsimp only at got
    rw [hit] at got
    exact ih got
  | case3 lo hi ok mid hit ih =>
    rw [search,if_pos ok] at got
    dsimp only at got
    rw [hit] at got
    exact ih got
  | case4 lo hi ok mid hit =>
    rw [search,if_pos ok] at got
    dsimp only at got
    rw [hit] at got
    contradiction
  | case5 lo hi empty =>
    rw [search,if_neg empty] at got
    contradiction

theorem queried (got : query t xs = some v) : ∃ i, t.tags[i]? = some v ∧ probe t xs i = some .eq := by
  unfold query at got
  cases h : bucket t xs with
  | none => rw [h] at got; contradiction
  | some pair => rw [h] at got; exact found got

end ViveProofs.Codes.Lookup
