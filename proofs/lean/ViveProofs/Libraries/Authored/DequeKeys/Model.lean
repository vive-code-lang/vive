-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Ring.Open
import ViveProofs.Libraries.Authored.Catalog.Keyed

/-! Each physical run covers an interval of the logical sequence. -/
namespace ViveProofs.Libraries.Authored.DequeKeys
open Vive.Core Reference Library IndexedSort Collection.Ring

structure Query (key : StructuralKeys.Plan) extends Request where
  needle : Value
  ready : key.Ready needle
  all : ∀ i, i < ring.len → key.Ready (ring.at_ i)

structure Run (ring : Data) where
  offset : Nat
  base : Nat
  size : Nat
  logical : offset + size ≤ ring.len
  physical : base + size ≤ ring.cap
  position : ∀ i, i < size → ring.bucket (offset+i) = base+i

namespace Query
variable (r : Query k)

def front : Run r.ring where
  offset := 0
  base := r.ring.head
  size := r.ring.first
  logical := by unfold Data.first; omega
  physical := by have := r.valid.head_le; unfold Data.first; omega
  position i h := by simpa using r.valid.front i h

def back : Run r.ring where
  offset := r.ring.first
  base := 0
  size := r.ring.second
  logical := by unfold Data.second Data.first; omega
  physical := by have := r.valid.length; unfold Data.second; omega
  position i h := by simpa using r.valid.back i h

def args (out : Option Value) : Slots := #[ref r.ring.value,ref r.needle,out]
def match_ (i : Nat) := k.stream (r.ring.at_ i) = k.stream r.needle

theorem fetch (site : q.code[pc]? = some (.step (.borrowCell dst src idx) y z))
    (inside : i < r.ring.len) (table : liveAt (packed n s) src = .ok (.reference r.ring.storage))
    (number : readArg (packed n s) idx = .ok (r.ring.bucket i).toUInt64)
    (next : At p pol q n y m (Bank.set s dst (ref (r.ring.at_ i))) P) : At p pol q n pc m s P := by
  have fits := Nat.lt_trans (r.valid.inside inside) r.valid.fits.1
  refine At.advance site (ok := true) ?_ next
  simp only [runOp,table,number,Data.storage,bind,Except.bind,pure,Except.pure,
    UInt64.toNat_ofNat_of_lt' fits,r.valid.cell inside,packed_set]
  rfl

end Query
end ViveProofs.Libraries.Authored.DequeKeys
