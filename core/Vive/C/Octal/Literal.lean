-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.C.Octal

/-- Three octal digits per byte keep embedded data independent of the
    C source encoding and prevent adjacent digits from extending an escape. -/
def push (text : String) (byte : UInt8) : String :=
  text.push '\\' |>.push (oct (byte / 64)) |>.push (oct (byte / 8)) |>.push (oct byte)
where
  @[inline] oct (n : UInt8) := inline Char.ofUInt8 (48 + n % 8)

def literal (data : Array UInt8) : String :=
  (data.foldl push "\"").push '"'

end Vive.C.Octal
