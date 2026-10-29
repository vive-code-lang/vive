import Vive.Values.Native.Instructions

namespace Vive.Values.Native

open Instructions Target

/-- Each emitted translation unit chooses symbols outside its foreign names. -/
def BlockSymbols.header (symbols : BlockSymbols) (family includeFile : String) : String :=
  let stem := "VV_" ++ family
  String.intercalate "\n" ["#if " ++ clangX86Speed, "#define " ++ stem ++ "_TRY " ++ symbols.attempt,
    "#define " ++ stem ++ "_BLOCK " ++ symbols.block, "#include \"" ++ includeFile ++ "\"",
    "#undef " ++ stem ++ "_BLOCK", "#undef " ++ stem ++ "_TRY", "#endif"]

def BlockSymbols.sha1Entry (symbols : BlockSymbols) (view : String) : Statement :=
  .whenTarget clangX86Speed <| Statement.text <| "  if (" ++ view ++ ".len >= 92 && " ++
    symbols.attempt ++ "(" ++ view ++ ".data)) return true;"

end Vive.Values.Native
