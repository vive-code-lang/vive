-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Memory

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Records

def take (s : Bank) (i : Nat) := Bank.set s i none
def place (s : Bank) (x : Nat × Value) := Bank.set s x.1 (some x.2)

private theorem taken (xs : List Nat) (s : Bank) :
    xs.foldl (fun a i => a.set! i none) (packed n s) = packed n (xs.foldl take s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    rw [List.foldl_cons,List.foldl_cons,packed_set]
    exact ih _

private theorem placed (xs : List (Nat × Value)) (s : Bank) :
    xs.foldl (fun (a : Slots) (i,v) => a.set! i (some v)) (packed n s) = packed n (xs.foldl place s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons item xs ih =>
    cases item
    rw [List.foldl_cons,List.foldl_cons]
    dsimp only
    rw [packed_set]
    exact ih _

def gather (s : Bank) (i : Nat) (fields : List Nat) (vs : List Value) :=
  Bank.set (fields.foldl take s) i (some (.record vs))
def scatter (s : Bank) (i : Nat) (fields : List Nat) (vs : List Value) :=
  (fields.zip vs).foldl place (Bank.set s i none)

theorem pack (site : q.code[pc]? = some (.step (.pack i fields) y z))
    (vs : List Value) (source : fields.mapM (liveAt (packed n s)) = .ok vs)
    (next_ : At p pol q n y m (gather s i fields vs) P) : At p pol q n pc m s P := by
  refine At.advance site (ok:=true) ?_ next_
  simp only [runOp,source,bind,Except.bind,pure,Except.pure,taken,packed_set]
  rfl

theorem inject (site : q.code[pc]? = some (.step (.inject i tag fields) y z))
    (vs : List Value) (source : fields.mapM (liveAt (packed n s)) = .ok vs)
    (next_ : At p pol q n y m (gather s i fields (.word tag.toUInt64::vs)) P) : At p pol q n pc m s P := by
  refine At.advance site (ok:=true) ?_ next_
  simp only [runOp,source,bind,Except.bind,pure,Except.pure,taken,packed_set]
  rfl

theorem caseOf (site : q.code[pc]? = some (.step (.caseOf i tag fields false) y z))
    (vs : List Value) (source : variantAt (packed n s) i false = .ok (tag,vs))
    (next_ : At p pol q n y m (scatter s i fields vs) P) : At p pol q n pc m s P := by
  refine At.advance site (ok:=true) ?_ next_
  simp [runOp,source,bind,Except.bind,pure,Except.pure,packed_set,placed,scatter,-Array.set!_eq_setIfInBounds]

theorem unpack (site : q.code[pc]? = some (.step (.unpack i fields) y z))
    (vs : List Value) (source : liveAt (packed n s) i = .ok (.record vs))
    (next_ : At p pol q n y m (scatter s i fields vs) P) : At p pol q n pc m s P := by
  refine At.advance site (ok:=true) ?_ next_
  simp only [runOp,source,bind,Except.bind,pure,Except.pure,packed_set,placed]
  rfl

end Records

end ViveProofs.Libraries.BTree
