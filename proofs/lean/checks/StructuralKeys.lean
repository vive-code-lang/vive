-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Source.Module
import ViveProofs.Typing.Producer.Images
import ViveProofs.Libraries.StructuralKeys

open ViveProofs.Libraries.StructuralKeys

run_cmd
  discard <| IO.ofExcept ViveProofs.Typing.Producer.Images.certifyCompiler
  let cases := [("bench/derived-keys/keys.vive",["packet_order","packet_hash","packet_equal","empty_record","phantom","word_alias","same_words","signed_digest"]),
    ("bench/borrowed-hash/probe.vive",["hash_views"]),("bench/borrowed-order/priority.vive",["projected"]),
    ("tests/integration/integers/kernels.vive",["ranked","matched"])]
  let mut workers := 0
  for (file,roots) in cases do
    let files ← Vive.Source.load ("../../core/" ++ file)
    for root in roots do
      let cert ← IO.ofExcept (certify files root)
      if cert.requests.isEmpty then throwError "{root}: expected generated keys"
      workers := workers + cert.requests.length
  let path ← IO.FS.realPath "../../core/bench/derived-keys/keys.vive"
  let extra := "
record Stamped tag:i16 kind:u8
pub fn stamp(edit x y:Stamped) -> order hash:word ! order hash
  value.cmp order x y
  value.hash hash y
  value.eq x y ?
"
  let files ← Vive.Source.load path [(path.toString,extra)]
  let stamp ← IO.ofExcept (certify files "stamp")
  workers := workers + stamp.requests.length
  IO.println s!"Checked {workers} structural key workers in the selected client graphs."
