import Vive.Values.IR

/-! Resolve word arithmetic and comparison instruction names. -/
namespace Vive.Values.Check

def wordBin : String → Option Bin
  | "add" => some .add | "sub" => some .sub | "mul" => some .mul | "mulhi" => some .mulHi
  | "xor" => some .xor | "shl" => some .shl | "shr" => some .shr | "and" => some .band | "or" => some .bor | _ => none

def wordCmp : String → Option Cmp
  | "eq" => some .eq | "lt" => some .lt | "le" => some .le | _ => none

end Vive.Values.Check
