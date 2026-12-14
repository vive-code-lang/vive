-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Ring.Open
import Vive.Core.Reference.Library.Collection.Ring.Member.Run
import ViveProofs.Libraries.Authored.Catalog.Keyed

/-! Each physical run covers an interval of the logical sequence. -/
namespace ViveProofs.Libraries.Authored.DequeKeys
open Vive.Core Reference Library IndexedSort Collection.Ring

structure Query (key : StructuralKeys.Plan) extends Request where
  needle : Value
  ready : key.Ready needle
  all : ∀ i, i < ring.len → key.Ready (ring.at_ i)

abbrev Run := Collection.Ring.Run

namespace Query
variable (r : Query k)

def front : Run r.ring := r.toRequest.front
def back : Run r.ring := r.toRequest.back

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
