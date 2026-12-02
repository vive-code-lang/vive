-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Operands

namespace Vive.Core.Native

private def fitted (s : Loops.Storage.Sites) := s!"vv_links_fit_{s.metadata}"

def Emitter.storagePrelude (e : Emitter) : List String :=
  e.loops.storage.sites.toList.map fun s =>
    let record := e.place s.root
    let mask := s!"{record}->f{s.schema.mask}"
    let extent := s!"{record}->f{s.schema.words}.len"
    let capacity := s!"{record}->f{s.schema.cells}.cap"
    s!"  const bool {fitted s} = {mask} < {extent} && {capacity} <= {extent} - {mask} - 1;"

/-- The ordinary check remains the fallback for a descriptor whose shape
does not satisfy the version's geometry. -/
def Emitter.storageSite? (e : Emitter) (pc : Nat) (op : Op) : Option Loops.Storage.Sites :=
  (e.loops.storage.guardAt? pc).filter fun site =>
    match e.proc.code[pc]?,op with
    | some (.step (.load _ v i) ..),.load _ a j =>
      site.metadata == pc && v == a && decide (i = j)
    | some (.step (.borrowCell _ v i) ..),.borrowCell _ a j =>
      site.cell == pc && site.liveLinks && v == a && decide (i = j)
    | _,_ => false

def Emitter.storageTest (e : Emitter) (pc : Nat) (op : Op) (ordinary : String) : String :=
  (e.storageSite? pc op).elim ordinary fun s => s!"({fitted s} || ({ordinary}))"

end Vive.Core.Native
