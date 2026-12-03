-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Codes.Lookup

/-! Both long names have the same bucket, length, first sixteen
    bytes and final byte. The overlapping last word distinguishes them. -/

run_cmd
  let text := "namespace status
codes Kind lookup decode
  Ready=32 Prepared
  MultiwordState00A0 MultiwordState00B0=0xffffffffffffffff
end
codes Channel c VIVE_CODES_CHANNEL lookup channel by label
  columns flags:u8 label:bytes
  Input 1 \"in\"
  Output 2 \"\\xffout\\0\"
end"
  let files : Vive.Source.Files := {texts := [("status.vive",text)]}
  for root in ["status_decode","status_channel"] do
    discard <| IO.ofExcept (ViveProofs.Codes.Lookup.certify files root)
