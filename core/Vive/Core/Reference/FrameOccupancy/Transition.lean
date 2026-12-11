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
  | .lendOctets dst _ => some {yes := a.set! dst .bytes}
  | .endLoans xs => some { yes := clear a xs }
  | _ => none

def transfers (rs : List Record) (a : Facts) (typed : Nat → Layout) (op : Op) : Option Edges :=
  dense rs a typed op <|> slices rs a typed op <|> copies rs a op <|> variants rs a op <|> compact rs a op <|> host rs a op <|> objects rs a typed op

def primitive (rs : List Record) (d : Proc) (a : Facts) (op : Op) : Option Edges :=
  let typed := fun i => layout rs (Check.slotAt d i).ty
  simple d a op <|> projection rs a typed op <|> aggregate rs a typed op <|> storage rs a typed op <|> sparse rs a op <|> octets a op <|> growth a op <|> transfers rs a typed op

end Vive.Core.Reference.FrameOccupancy.Composition
