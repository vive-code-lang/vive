-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Libraries.WordMap

/-! The facade declares provider bindings. A forwarding client asks the
    compiler to instantiate each public operation on the word map. -/
open ViveProofs Vive.Core.Reference.Library.WordMap

run_cmd
  let source := "module maps;
import std.hashmap as h;
pub len(view m:h.Map)->Result[h.Count,h.Refused] { return h.len(m); }
pub capacity(view m:h.Map)->Result[h.Count,h.Refused] { return h.capacity(m); }
pub is_empty(view m:h.Map)->Result[Bool,h.Refused] { return h.is_empty(m); }
pub contains(edit m:h.Map,k:h.Key)->Result[Bool,h.Refused] { return h.contains(m,k); }
pub get(view m:h.Map,k:h.Key)->Result[h.Value,h.Empty] { return h.get(m,k); }
pub release(take m:h.Map)->Result[h.Done,h.Done] { return h.release(m); }"
  let overlay := Std.HashMap.ofList [("maps.vive",source),
    ("std/hashmap.vive", ← IO.FS.readFile "../../surface/std/hashmap.vive")]
  let files ← Supplied.Snapshot.load "maps.vive" "../../core/std/owned_hash_map.vive" overlay
  let select ← IO.ofExcept (Supplied.prepare files)
  for q in Query.all do
    let cert ← IO.ofExcept <| select q.name >>= fun selected => Libraries.WordMap.inspect selected q
    IO.println s!"std.hashmap.{q.name}: {cert.worker.cost.fixed} + {cert.worker.cost.rate} per skipped bucket"
  let n ← IO.ofExcept (select "len")
  if (Libraries.WordMap.inspect n .capacity).isOk then
    throwError "map length was certified as capacity"
