-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Compiler.Package.Codec
import ViveProofs.Codes.CHeader
import ViveProofs.Parser.Family.Lookup.Readback

/-! Both long names have the same bucket, length, first sixteen
    bytes and final byte. The overlapping last word distinguishes them.
    Serialize the actual retained rows and call the package macro emitter. -/

run_cmd
  let text := "namespace status
fn keep(val x:word) -> y:word
  /*
namespace phantom
  */
  y = x
codes\tKind c VIVE_CODES_KIND lookup decode =
  columns end
  ITEM Ready=32 Prepared
  MultiwordState00A0 MultiwordState00B0=0xffffffffffffffff
codes IOChannel2Flags c lookup channel by label columns flags:u8 label:bytes=.. gain:f32 delay:f64
  (Plain Same) 1 0 0
  Alias 2 label: end 0 0
  Input Kind::Ready \"in, (put)\" -0.0 -5e-324
  Output 2 label: b\"\\xffout\\07\" 1.0 1e999
codes Field c lookup field = Empty Full=0xffffffffffffffff"
  let files : Vive.Source.Files := {texts := [("status.vive",text)]}
  let modules ← IO.ofExcept files.modules
  let script := "import json, sys
from tools.packages import headers, images
codes = images.code_declarations(dict(headers=json.loads(sys.argv[1])))
sys.stdout.buffer.writelines(headers.code_macros(codes))"
  let header ← IO.Process.run {cmd := "python3",args := #["-c",script,(Lean.toJson modules).compress],
                               cwd := some "../../core"}
  for (root,symbol) in [("status_decode","VIVE_CODES_KIND"),("status_channel","VIVE_CODES_IO_CHANNEL2_FLAGS"),("status_field","VIVE_CODES_FIELD")] do
    discard <| IO.ofExcept (ViveProofs.Parser.Family.Lookup.certify files root)
    discard <| IO.ofExcept (ViveProofs.Codes.CHeader.both files root symbol header)
  -- This changes the exact value while rounding to the same binary32.
  let corrupt := header.replace "0x1.0000000000000p+0f" "0x1.0000000000001p+0f"
  if (ViveProofs.Codes.CHeader.certify files "status.vive" "VIVE_CODES_IO_CHANNEL2_FLAGS" corrupt).isOk then
    throwError "accepted altered hexadecimal coefficient"

/-! Exercise all three window widths with the checked graph. The last
    three keys differ at indices 8 and 24. Both lie between the fixed
    samples, and no single moving window can read both. -/
run_cmd
  let stem := "prefix_with_a_shared_center_and_tail"
  let check (text : String) := do
    let files : Vive.Source.Files := {texts := [("words.vive","codes Names lookup read_word = " ++ text ++ "\n")]}
    let c ← IO.ofExcept (ViveProofs.Parser.Family.Lookup.certify files "read_word")
    return match c.kernel with
      | .single _ t _ => some t.shape.width
      | _ => none
  for key in ["x", "xx", "xxxx"] do
    let width ← check s!"{key} {stem}_one {stem}_two {stem}_three"
    unless width == some key.length do throwError "missing certified single-candidate spelling worker"
  let gap := String.mk (List.replicate 15 'x')
  let tail := String.mk (List.replicate 235 'x')
  let pair := s!"aaaaaaaaA{gap}x{tail} aaaaaaaaB{gap}x{tail}"
  unless (← check pair).isSome do throwError "missing length-indexed spelling worker"
  if (← check s!"{pair} aaaaaaaaA{gap}y{tail}").isSome then
    throwError "attempted single-candidate search with indistinguishable windows"
