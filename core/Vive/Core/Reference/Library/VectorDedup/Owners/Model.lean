-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.OwnerKey.Equal
import Vive.Core.Reference.Library.Adapter.Cases

/-! Equal keys can belong to different allocations. Keep the first key
    of each run and record the later duplicates in release order. -/
namespace Vive.Core.Reference.Library.VectorDedup.Owners
open OwnerKey (Key)

structure Input where
  keys : List Key
  fits : keys.length < UInt64.size
  cap : Nat
  mem : Memory
  policy : RunPolicy

structure Result where
  kept : List Key
  released : List Key

def Result.prepend (r : Result) (xs : List Key) : Result := { r with kept := xs ++ r.kept }

def fold (x : Key) : List Key → Result
  | [] => ⟨[x],[]⟩
  | y :: ys =>
    if x.same y then
      let rest := fold x ys
      { rest with released := y :: rest.released }
    else (fold y ys).prepend [x]

def run : List Key → Result
  | [] => ⟨[],[]⟩
  | x::xs => fold x xs

def seek (i : Nat) (x : Key) : List Key → Option Nat
  | [] => none
  | y::ys => if x.same y then some i else seek (i+1) y ys

def first : List Key → Option Nat
  | [] => none
  | x::xs => seek 0 x xs

theorem intact {i x xs} (h : seek i x xs = none) : fold x xs = ⟨x::xs,[]⟩ := by
  induction xs generalizing i x with
  | nil => rfl
  | cons y ys ih =>
    by_cases e : x.same y
    · simp [seek,e] at h
    · simp only [seek,e,↓reduceIte] at h
      simp [fold,e,ih h,Result.prepend]

theorem unique {ks} (h : first ks = none) : run ks = ⟨ks,[]⟩ := by
  cases ks with
  | nil => rfl
  | cons x xs => exact intact h

private theorem partition {i x xs} (h : seek i x xs = some j) :
    ∃ before y ys, j = i+before.length ∧ x::xs = before ++ y::ys ∧
      fold x xs = (fold y ys).prepend before := by
  induction xs generalizing i x with
  | nil => contradiction
  | cons k rest ih =>
    by_cases e : x.same k
    · exact ⟨[],x,k::rest,by simpa [seek,e] using h.symm,rfl,rfl⟩
    · simp only [seek,e,↓reduceIte] at h
      obtain ⟨pre,y,ys,pos,all,out⟩ := ih h
      exact ⟨x::pre,y,ys,by simp only [List.length_cons];omega,by rw [all];rfl,
        by simp [fold,e,out,Result.prepend]⟩

theorem located {ks} (h : first ks = some j) :
    ∃ before y ys, j = before.length ∧ ks = before ++ y::ys ∧
      run ks = (fold y ys).prepend before := by
  cases ks with
  | nil => contradiction
  | cons x xs => simpa [run] using partition h

def residents (xs : List Key) : Array Value := (xs.map Key.owner).toArray
def settle (m : Memory) (xs : List Key) := xs.foldl (fun acc x => Reference.release x.owner acc) m
def size (xs : List Key) := (xs.map (fun x => 1+x.cells.size)).sum

def spec (r : Input) : Adapter.Call :=
  let out := run r.keys
  ⟨#[some (.buffer r.cap (residents r.keys))],r.mem,r.policy,size r.keys,true,
    #[some (.buffer r.cap (residents out.kept))],settle r.mem out.released⟩

theorem size_suffix (pre tail_ : List Key) : size tail_ ≤ size (pre++tail_) := by
  induction pre with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [size,List.cons_append,List.map_cons,List.sum_cons] at *
    omega

private def wordsOf (x : Key) := x.cells.toList

private theorem equalRuns (x : Key) (xs : List Key) (acc : List (List UInt64)) :
    List.eraseReps.loop (wordsOf x) (xs.map wordsOf) acc =
      acc.reverse ++ (fold x xs).kept.map wordsOf := by
  induction xs generalizing x acc with
  | nil => simp [List.eraseReps.loop,fold]
  | cons y ys ih =>
    have eq_ : (wordsOf x == wordsOf y) = x.same y := by
      apply Bool.eq_iff_iff.mpr
      simp [wordsOf,Key.same]
    by_cases e : x.same y
    · simp [List.eraseReps.loop,eq_,e,ih,fold]
    · simp [List.eraseReps.loop,eq_,e,ih,fold,Result.prepend]

theorem contents (xs : List Key) :
    (run xs).kept.map (fun x => x.cells.toList) = (xs.map (fun x => x.cells.toList)).eraseReps := by
  cases xs with
  | nil => rfl
  | cons x xs => exact (equalRuns x xs []).symm

private theorem partitioned (x : Key) (xs : List Key) :
    ((fold x xs).kept ++ (fold x xs).released).Perm (x::xs) := by
  induction xs generalizing x with
  | nil => exact .refl _
  | cons y ys ih =>
    by_cases e : x.same y
    · simp only [fold,e,↓reduceIte]
      exact (List.perm_middle.trans ((ih x).cons y)).trans (.swap x y ys)
    · simp only [fold,e,↓reduceIte,Result.prepend]
      exact (ih y).cons x

theorem accounted (xs : List Key) : ((run xs).kept ++ (run xs).released).Perm xs := by
  cases xs with
  | nil => exact .refl _
  | cons x xs => exact partitioned x xs

theorem releases (m : Memory) (xs : List Key) :
    (settle m xs).released.toList = m.released.toList ++ xs.map Key.id := by
  induction xs generalizing m with
  | nil => simp [settle]
  | cons x xs ih =>
    change (settle (Reference.release x.owner m) xs).released.toList = _
    rw [ih]
    simp [Key.owner,Reference.release]

end Vive.Core.Reference.Library.VectorDedup.Owners
