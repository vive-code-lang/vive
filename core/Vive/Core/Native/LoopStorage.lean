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
def Emitter.storageTest (e : Emitter) (pc : Nat) (op : Op) (ordinary : String) : String := Id.run do
  let some s := e.loops.storage.guardAt? pc | return ordinary
  let some (.step current ..) := e.proc.code[pc]? | return ordinary
  match current,op with
  | .borrowCell _ a i,.borrowCell _ b j | .load _ a i,.load _ b j =>
    return if a == b && i == j then s!"({fitted s} || ({ordinary}))" else ordinary
  | _,_ => return ordinary

end Vive.Core.Native
