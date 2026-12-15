-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Grow.Model

namespace ViveProofs.Libraries.BTree.Insert.Grow

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {s : Bank} {P : Post} {x : Value} {grow : Nat → Value}

theorem reserve (site : q.code[pc]?=some (.step (.reserve dst cap) y z)) (width : n < UInt64.size)
    (val : liveAt (packed len s) dst = .ok x) (arg : readArg (packed len s) cap = .ok n.toUInt64)
    (method : x.growth=some (old,grow)) (fixed : n ≤ old → grow n=x)
    (restore : packed len (s.set dst (some x))=packed len s)
    (grant : ∀ after, ask pol m n old=(true,after) → At p pol q len y after (s.set dst (some (grow n))) P)
    (deny : ∀ after, ask pol m n old=(false,after) → At p pol q len z after s P) :
    At p pol q len pc m s P := by
  by_cases enough : n ≤ old
  · refine At.advance site (ok:=true) ?_ (grant m (if_pos enough))
    simp only [runOp,val,method,arg,bind,Except.bind,pure,Except.pure,UInt64.toNat_ofNat_of_lt' width,
      enough,↓reduceIte,fixed enough,restore]
  obtain ⟨b,out,eq⟩ : ∃ b out, Reference.request pol m (n-old)=(b,out) := ⟨_,_,rfl⟩
  have receipt : ask pol m n old=(b,out) := (if_neg enough).trans eq
  cases b with
  | false =>
    refine At.advance site (ok:=false) ?_ (deny _ receipt)
    simp [runOp,val,method,arg,bind,Except.bind,pure,Except.pure,UInt64.toNat_ofNat_of_lt' width,enough,eq]
  | true =>
    refine At.advance site (ok:=true) ?_ (grant _ receipt)
    simp [runOp,val,method,arg,bind,Except.bind,pure,Except.pure,UInt64.toNat_ofNat_of_lt' width,enough,eq,
      packed_set,-Array.set!_eq_setIfInBounds]

theorem owner (site : q.code[pc]?=some (.step (.reserve dst cap) y z)) (a : Indices) (width : n < UInt64.size)
    (val : liveAt (packed len s) dst = .ok (.owner a.id_ a.table)) (arg : readArg (packed len s) cap = .ok n.toUInt64)
    (restore : packed len (s.set dst a.slot)=packed len s)
    (grant : ∀ after, ask pol m n a.size=(true,after) → At p pol q len y after (s.set dst (words a n).slot) P)
    (deny : ∀ after, ask pol m n a.size=(false,after) → At p pol q len z after s P) :
    At p pol q len pc m s P :=
  reserve site width val arg rfl (fun low => congrArg (Value.owner _) (keep _ low)) restore grant deny

end ViveProofs.Libraries.BTree.Insert.Grow
