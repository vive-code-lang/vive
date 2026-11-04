import Vive.Core.Native.Sha256

open Vive.C (Statement)

namespace Vive.Core.Native

open Instructions Target
open Vive.Core.Native.WordBlocks (Plan Symbols)

/-- Each emitted translation unit chooses symbols outside its foreign names. -/
private def blockHeader (symbols : Symbols) : String :=
  let stem := "VV_" ++ symbols.family
  String.intercalate "\n" ["#define " ++ stem ++ "_BLOCK " ++ symbols.block, "#include \"" ++ symbols.includeFile ++ "\"",
    "#undef " ++ stem ++ "_BLOCK"]

def wordBlockEntry (view : String) : Plan → Statement
  | .resident symbols extent =>
    .whenTarget speed <| Statement.text <| "  if (" ++ view ++ ".len >= " ++ toString extent ++ ") { " ++
      symbols.block ++ "(" ++ view ++ ".data); return true; }"
  | .stream plan => streamEntry plan view

def wordBlockHeaders (helper : String → String) (plans : List Plan) : List String :=
  let resident := plans.filterMap fun | .resident symbols _ => some symbols | .stream _ => none
  let streams := plans.filterMap (·.stream?)
  let symbols := (resident ++ streams.map (·.symbols)).eraseDups
  if symbols.isEmpty then [] else
  let names := ["sha_read","sha_write","sha_ror","sha256_round"]
  let macroName := fun (name : String) => "VV_" ++ name.toUpper
  ["#if " ++ speed] ++ names.map (fun n => "#define " ++ macroName n ++ " " ++ helper n) ++
    ["#include \"sha_words.h\""] ++ symbols.map blockHeader ++ streams.map streamTableDefinition ++
    names.map (fun n => "#undef " ++ macroName n) ++ ["#endif"]

end Vive.Core.Native
