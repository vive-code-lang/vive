-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.C.Octal

/-- Three octal digits per byte keep embedded data independent of the
    C source encoding and prevent adjacent digits from extending an escape. -/
def push (text : String) (byte : UInt8) : String :=
  let n := byte.toNat
  text.push '\\' |>.push (n / 64).digitChar |>.push (n / 8 % 8).digitChar |>.push (n % 8).digitChar

def literal (data : Array UInt8) : String :=
  (data.foldl push "\"").push '"'

end Vive.C.Octal
