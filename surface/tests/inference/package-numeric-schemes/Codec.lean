-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- Required-definition codec, compatibility and zero-demand controls.
import Vive.Surface.Package.Interface

open Lean Vive.Surface Vive.Surface.Package

private def require (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def has (text needle : String) : Bool := (text.splitOn needle).length > 1

private def collect (text : String) : Except String Interface := do
  let path := "/tmp/package-scheme-codec.vive"
  let unit <- parseModule path text .implementation
  let owner : Interface := {package := "codec@1",name := "codec",path}
  owner.collect unit path true text

private def firstRow (api : Json) : Except String Json := do
  let rows <- (<- api.getObjVal? "sourceSchemes").getArr?
  let some row := rows[0]? | throw "missing proposed scheme row"
  return row

private def changeFirst (api row : Json) : Except String Json := do
  let rows <- (<- api.getObjVal? "sourceSchemes").getArr?
  return api.setObjVal! "sourceSchemes" (.arr (rows.set! 0 row))

private def rejects (api : Json) (why : String) : IO Unit :=
  require (Interface.fromApi api |>.toOption.isNone) ("unexpected codec admission: " ++ why)

private def source := "module codec;\n" ++
  "pub domain Count = 0..9;\n" ++
  "pub identity(x:Count)->Count { return x; }\n" ++
  "/* café 𠀀 preceding a same-line declaration */ pub minimum[T](a:T,b:T)->T {\n" ++
  "  if a<b { /* α 𠀀 must survive inside the slice */ return a; } return b;\n" ++
  "}\n" ++
  "pub maximum[T](a:T,b:T)->T { if a<b { return b; } return a; }\n"

def main : IO Unit := do
  -- Independently fix the previous empty interface shape and byte encoding.
  let empty : Interface := {package := "codec@1",name := "codec",path := "codec.vive"}
  let expected := Json.mkObj [
    ("module",toJson "codec"),("package",toJson "codec@1"),
    ("core",Json.mkObj []),("types",Json.mkObj []),
    ("public_types",toJson ([] : List String)),("imports",Json.mkObj []),
    ("functions",toJson (#[] : Array Json))]
  require (empty.api.compress == expected.compress) "scheme-free API bytes changed"
  require ((empty.api.getObjVal? "sourceSchemes").toOption.isNone) "empty key was emitted"
  let emptyAgain <- IO.ofExcept (Interface.fromApi empty.api)
  require (emptyAgain.api.compress == expected.compress) "scheme-free roundtrip changed bytes"

  let owner <- IO.ofExcept (collect source)
  require (owner.schemes.size == 2) "multiple definitions were capped or lost"
  require (owner.members.contains "identity" && owner.types.contains "Count") "independent ordinary declarations were rejected"
  let api := owner.api
  let rows <- IO.ofExcept ((<- IO.ofExcept (api.getObjVal? "sourceSchemes")).getArr?)
  let names <- IO.ofExcept (rows.mapM (·.getObjValAs? String "name"))
  require (names == #["maximum","minimum"]) "required rows are not sorted by name"
  for row in rows do
    let name <- IO.ofExcept (row.getObjValAs? String "name")
    let payload <- IO.ofExcept (row.getObjValAs? String "source")
    let unit <- IO.ofExcept (parseModule "codec@1/codec" payload .source)
    require (unit.imports.isEmpty && unit.declarations.size == 1) "payload leaked an import or neighboring declaration"
    require (unit.declarations[0]!.name.text == name) "payload selected the wrong authored declaration"
    require unit.declarations[0]!.isPublic "payload lost public declaration authority"
    if name == "minimum" then
      require (has payload "α 𠀀 must survive") "Unicode/comment bytes inside the declaration changed"
      require (!has payload "maximum" && !has payload "identity") "minimum slice leaked another definition"
    else require (!has payload "minimum") "maximum slice leaked another definition"
  let again <- IO.ofExcept (Interface.fromApi api)
  require (again.api.compress == api.compress) "required-definition roundtrip is not byte stable"

  let row <- IO.ofExcept (firstRow api)
  rejects (<- IO.ofExcept (changeFirst api (row.setObjVal! "origin" (toJson "other@1/codec")))) "wrong canonical origin"
  rejects (<- IO.ofExcept (changeFirst api (row.setObjVal! "name" (toJson "renamed")))) "wrong declared name"
  let missing := Json.mkObj [("name",toJson "maximum"),("origin",toJson "codec@1/codec")]
  rejects (<- IO.ofExcept (changeFirst api missing)) "missing required source"
  rejects (api.setObjVal! "sourceSchemes" .null) "malformed required-definition table"
  let invalidBodies := #[
    "module codec; maximum[T](a:T,b:T)->T { return a; }",
    "module codec; pub maximum[T](a:T,b:T)->T { return missing; }",
    "module codec; pub maximum[T](a:T,b:T)->T { return helper(a); }",
    "module codec; pub maximum[T](a:T,b:T)->T { if true { return a; } }",
    "module codec; import other as o; pub maximum[T](a:T,b:T)->T { return a; }",
    "module codec; pub maximum[T](a:T,b:T)->T !{spawn} { return a; }",
    "module codec; domain Closed=0..9; pub maximum[T](a:T,b:T)->T { return a; }",
    "module codec; pub maximum[T](a:T,b:T)->T { return a; } pub extra[T](a:T)->T { return a; }"]
  for body in invalidBodies do
    -- There are no calls/demanded instances in this codec test. Definition-level
    -- lexical/body validity must therefore fail before instance specialization.
    rejects (<- IO.ofExcept (changeFirst api (row.setObjVal! "source" (toJson body)))) "invalid zero-demand definition"
  let ordinaryAgain <- IO.ofExcept (collect "module codec; pub domain Count=0..9; pub identity(x:Count)->Count { return x; }")
  require (ordinaryAgain.schemes.isEmpty && (ordinaryAgain.api.getObjVal? "sourceSchemes").toOption.isNone) "ordinary module gained a scheme key"
  IO.println "package scheme codec controls: passed"
