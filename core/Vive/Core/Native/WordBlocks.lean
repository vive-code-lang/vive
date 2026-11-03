import Vive.Core.Native.Sha256

open Vive.C (Statement)

namespace Vive.Core.Native

open Instructions Target
open Vive.Core.Native.WordBlocks (Plan Symbols)

/-- Each emitted translation unit chooses symbols outside its foreign names. -/
private def blockHeader (symbols : Symbols) : String :=
  let stem := "VV_" ++ symbols.family
  String.intercalate "\n" ["#if " ++ clangX86Speed, "#define " ++ stem ++ "_TRY " ++ symbols.attempt,
    "#define " ++ stem ++ "_BLOCK " ++ symbols.block, "#include \"" ++ symbols.includeFile ++ "\"",
    "#undef " ++ stem ++ "_BLOCK", "#undef " ++ stem ++ "_TRY", "#endif"]

def wordBlockEntry (view : String) : Plan → Statement
  | .resident symbols extent =>
    .whenTarget clangX86Speed <| Statement.text <| "  if (" ++ view ++ ".len >= " ++ toString extent ++ " && " ++
      symbols.attempt ++ "(" ++ view ++ ".data)) return true;"
  | .stream plan => streamEntry plan view

def wordBlockHeaders (plans : List Plan) : List String :=
  let resident := plans.filterMap fun | .resident symbols _ => some symbols | .stream _ => none
  let streams := plans.filterMap (·.stream?)
  let symbols := (resident ++ streams.map (·.symbols)).eraseDups
  symbols.map blockHeader ++ streams.map streamTableDefinition

end Vive.Core.Native
