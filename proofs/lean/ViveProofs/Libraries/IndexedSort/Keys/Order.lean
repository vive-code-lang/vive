-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Words

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library

namespace Keys

theorem meansWord (body : Body q Words.code 2) : Means p q (.scalar .word) Words.order := by
  intro pol m x y a b
  obtain ⟨i,rfl⟩ := Words.loaded a
  obtain ⟨j,rfl⟩ := Words.loaded b
  obtain ⟨fuel,h⟩ := Words.compare (p := p) (pol := pol) (m := m) body i j 1
  exact ⟨fuel,Words.rank i j,h,Rank.integerKeys i j UInt64.le_iff_toNat_le UInt64.le_iff_toNat_le⟩

def value (v : Value) := (ObjectCodec.raw? v).getD 0

def integerOrder (r : IntRep) := Order.integers.on fun x => r.decode (value x)

def Field (x : Value) (i : Nat) : Value :=
  match x with
  | .record fs => fs[i]?.getD default
  | _ => default

/-- Comparisons project the designated fields in declaration order.
    Scalar keys denote mathematical integers. -/
inductive Key where
  | word
  | integer (r : IntRep)
  | unit
  | member (position : Nat) (key tail : Key)
  deriving Repr, DecidableEq

def Key.order : Key → Order Value
  | .word => Words.order
  | .integer r => integerOrder r
  | .unit => .tie
  | .member i k next => (k.order.on (Field · i)).join next.order

end Keys

end ViveProofs.Libraries.IndexedSort
