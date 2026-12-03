-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Libraries.WordMap

/-! Check every public declaration of the captured map module. The
    verifier derives its forwarding calls from the parsed signatures. -/
open ViveProofs Libraries.WordMap

run_cmd
  let files ← Supplied.Snapshot.load "../../surface/std/hashmap.vive" "../../core/std/owned_hash_map.vive"
  let cert ← IO.ofExcept (certifyModule files)
  IO.println s!"std.hashmap: certified {cert.forwarding.names.length} public functions"

  -- These pairs share public parameter and result types. Their
  -- selected behavior or query transport distinguishes the roles.
  let len : Certificate _ "len" .len := cert.checked (.query .len)
  if (inspect len.entry.translation .capacity).isOk then
    throwError "map length was certified as capacity"
  let reserve : SizeCertificate _ "reserve" .reserve := cert.checked (.size .reserve)
  if (inspectSize reserve.entry.translation .shrink).isOk then
    throwError "map reservation was certified as shrinking"
  let borrowed : RemoveCertificate _ "remove_entry" .removeEntry := cert.checked (.remove .removeEntry)
  if (inspectRemove borrowed.entry.translation .takeEntry).isOk then
    throwError "a borrowed query was certified as a word passed by value"
