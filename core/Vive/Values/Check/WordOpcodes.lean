import Vive.Values.IR

/-! Resolve word arithmetic and comparison instruction names. -/
namespace Vive.Values.Check

def wordBin : String → Option Bin
  | "mulhi" => some .mulHi
  | name => IR.Bin.common? name

abbrev wordCmp := IR.Cmp.parse?

end Vive.Values.Check
