-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Libraries.WordMap

/-! The facade declares provider bindings. A forwarding client asks the
    compiler to instantiate each public operation on the word map. -/
open ViveProofs Vive.Core.Reference.Library.WordMap

run_cmd
  let source := "module maps;
import std.hashmap as h;
pub drain(take m:h.Map)->Result[h.Drain,h.Map] { return h.drain(m); }
pub drain_len(view d:h.Drain)->Result[h.Count,h.Refused] { return h.drain_len(d); }
pub drain_finish_empty(take d:h.Drain)->Result[h.Map,h.Drain] { return h.drain_finish_empty(d); }
pub release_drain(take d:h.Drain)->Result[h.Done,h.Done] { return h.release_drain(d); }
pub into_iter(take m:h.Map)->Result[h.MapInto,h.Map] { return h.into_iter(m); }
pub into_len(edit i:h.MapInto)->Result[h.Count,h.Refused] { return h.into_len(i); }
pub release_into(take i:h.MapInto)->Result[h.Done,h.Done] { return h.release_into(i); }
pub remove(edit m:h.Map,k:h.Key)->Result[h.Value,h.Empty] { return h.remove(m,k); }
pub take_entry(edit m:h.Map,k:h.Key)->h.Removal { return h.take_entry(m,k); }
pub remove_entry(edit m:h.Map,k:h.Key)->h.Removal { return h.remove_entry(m,k); }
pub insert(edit m:h.Map,k:h.Key,v:h.Value)->Result[h.Inserted,h.Refused] { return h.insert(m,k,v); }
pub upsert(edit m:h.Map,k:h.Key,v:h.Value)->Result[h.Done,h.Refused] { return h.upsert(m,k,v); }
pub reserve(edit m:h.Map,n:h.Count)->Result[h.Done,h.Refused] { return h.reserve(m,n); }
pub shrink_to(edit m:h.Map,n:h.Count)->Result[h.Done,h.Refused] { return h.shrink_to(m,n); }
pub shrink_to_fit(edit m:h.Map)->Result[h.Done,h.Refused] { return h.shrink_to_fit(m); }
pub init(n:h.Count)->Result[h.Map,h.Refused] { return h.init(n); }
pub clear(edit m:h.Map)->Result[h.Done,h.Refused] { return h.clear(m); }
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
  let init ← IO.ofExcept <| select "init" >>= Libraries.WordMap.inspectInit
  IO.println s!"std.hashmap.init: at most {init.worker.steps} Reference instructions"
  let clear ← IO.ofExcept <| select "clear" >>= Libraries.WordMap.inspectClear
  IO.println s!"std.hashmap.clear: {clear.worker.cost.fixed} + {clear.worker.cost.rate} per resident"
  for q in Iteration.Operation.all do
    discard <| IO.ofExcept <| select q.name >>= fun x => Libraries.WordMap.inspectIteration x q
    IO.println s!"std.hashmap.{q.name}: exact owner transfer and disposition"
  for q in Remove.Operation.all do
    discard <| IO.ofExcept <| select q.name >>= fun x => Libraries.WordMap.inspectRemove x q
    IO.println s!"std.hashmap.{q.name}: exact single-key removal"
  let borrowed ← IO.ofExcept (select "remove_entry")
  if (Libraries.WordMap.inspectRemove borrowed .takeEntry).isOk then
    throwError "a borrowed query was certified as a word passed by value"
  for q in Write.Operation.all do
    discard <| IO.ofExcept <| select q.name >>= fun x => Libraries.WordMap.inspectWrite x q
    IO.println s!"std.hashmap.{q.name}: exact single-key update"
  for q in Size.Operation.all do
    discard <| IO.ofExcept <| select q.name >>= fun x => Libraries.WordMap.inspectSize x q
    IO.println s!"std.hashmap.{q.name}: preserving all key/value pairs"
  let reserve ← IO.ofExcept (select "reserve")
  if (Libraries.WordMap.inspectSize reserve .shrink).isOk then
    throwError "map reservation was certified as shrinking"
  for q in Query.all do
    let cert ← IO.ofExcept <| select q.name >>= fun selected => Libraries.WordMap.inspect selected q
    IO.println s!"std.hashmap.{q.name}: {cert.worker.cost.fixed} + {cert.worker.cost.rate} per skipped bucket"
  let n ← IO.ofExcept (select "len")
  if (Libraries.WordMap.inspect n .capacity).isOk then
    throwError "map length was certified as capacity"
