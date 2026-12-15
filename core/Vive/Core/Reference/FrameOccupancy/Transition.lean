-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Transition.Values
import Vive.Core.Reference.FrameOccupancy.Transition.Storage
import Vive.Core.Reference.FrameOccupancy.Transition.Objects
import Vive.Core.Check.SlotNames
import Vive.Core.Reference.Provider.Scheduled

/-! Success and refusal frames for supported primitive instructions. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition
open Check

def simple (d : Proc) (a : Facts) : Op → Option Edges
  | .divmod q r _ d => some ⟨(a.set! q (.data .word)).set! r (.data .word),
      match d with | .lit n => if n == 0 then some a else none | _ => some a⟩
  | .releaseEmpty src => some ⟨a.set! src .vacant,some a⟩
  | .openWindow w => some ⟨a.set! w.dst .bytes,some a⟩
  | .alloc dst _ | .fromWords dst _ | .store dst .. => some ⟨a.set! dst (.data .owner),some a⟩
  | .move src dst => some { yes := (a.set! src .vacant).set! dst a[src]! }
  | .drop i | .clear i => some { yes := a.set! i .vacant }
  | .cmp .. | .boolEq .. | .shas .. | .joinStart | .choice | .byteStore .. => some ⟨a,some a⟩
  | .bank bank => some <| match bank with
    | .save .. => ⟨a,none⟩
    | .restore dst _ => ⟨a.set! dst (.data .word),some a⟩
    | .views i _ | .copy i .. => ⟨a.set! i (.data .owner),some a⟩
    | .cleanup => ⟨clear a (Provider.cleanup d),none⟩
  | .protocol op => some ⟨match op with | .recvWord _ i => a.set! i (.data .word) | _ => a,some a⟩
  | .load dst .. | .byteLoad dst .. | .octetLoad dst .. | .octetFind dst .. | .lookup dst _ => some ⟨a.set! dst (.data .word),some a⟩
  | .equalViews dst .. | .sfind dst .. | .smask dst .. | .countZeros _ dst _ | .set dst _ | .bin _ dst .. | .select _ dst .. | .len dst _ | .capacity dst _ | .slen dst _ | .scap dst _ =>
    some { yes := a.set! dst (.data .word) }
  | .endLoans xs => some { yes := clear a xs }
  | _ => none

/-- The physical frame check and typed transfer proofs route these
    operations to the same rules. -/
inductive Family where
  | simple | product | collection | dense | cursor | view | scalar | object | host | copy

@[inline] def family : Op → Family
  | .pack .. | .unpack .. | .inject .. | .caseOf .. => .product
  | .init .. | .sinit .. | .sput .. | .stake .. | .put .. | .take .. | .smove .. | .exchangeField ..
  | .smoveWithin .. | .srotate .. | .reserve .. => .collection
  | .cellNew .. | .cellTake .. | .cellStorage .. | .shrinkTo .. | .swap .. | .reverseRange .. | .exchange .. => .dense
  | .compactOpen .. | .compactClose .. | .compactNext .. | .compactNextBack .. | .compactKeep .. | .compactLast .. => .cursor
  | .borrow .. | .borrowCell .. | .openSlice .. | .openSpan .. => .view
  | .scalar .. => .scalar
  | .object .. | .lend .. | .restore .. => .object
  | .host .. => .host
  | .copyWithin .. | .extendWithin .. | .appendSlice .. | .copyFromSlice .. | .fillRange .. => .copy
  | _ => .simple

def products (rs : List Record) (a : Facts) (typed : Nat → Layout) (op : Op) :=
  aggregate rs a typed op <|> variants rs a op

def collections (rs : List Record) (a : Facts) (typed : Nat → Layout) (op : Op) :=
  storage rs a typed op <|> sparse rs a op <|> growth a op

def views (rs : List Record) (a : Facts) (typed : Nat → Layout) (op : Op) :=
  projection rs a typed op <|> slices rs a typed op

private def slotType (rs : List Record) (d : Proc) (i : Nat) := layout rs (Check.slotAt d i).ty

def primitive (rs : List Record) (d : Proc) (a : Facts) (op : Op) : Option Edges :=
  match family op with
  | .simple => simple d a op
  | .product => products rs a (slotType rs d) op
  | .collection => collections rs a (slotType rs d) op
  | .dense => dense rs a (slotType rs d) op
  | .cursor => compact rs a op
  | .view => views rs a (slotType rs d) op
  | .scalar => projection rs a (slotType rs d) op
  | .object => objects rs a (slotType rs d) op
  | .host => host rs a op
  | .copy => copies rs a op

end Vive.Core.Reference.FrameOccupancy.Composition
