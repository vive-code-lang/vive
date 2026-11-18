import Vive.Source.Word
import Vive.Core.IR.Program

/-! Resolve word arithmetic and comparison instruction names. -/
namespace Vive.Core.Check

def wordBin : String → Option Bin
  | "mulhi" => some .mulHi
  | name => IR.Bin.common? name

abbrev wordCmp := IR.Cmp.parse?

end Vive.Core.Check
