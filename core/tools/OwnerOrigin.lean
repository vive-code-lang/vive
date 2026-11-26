-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Authoring.OwnerOrigin

open Vive Lean

private def readSite (text : String) : Option Surface.Site := do
  let [line,col] := text.splitOn ":" | none
  let line ← line.toNat?
  let column ← col.toNat?
  guard (line > 0 && column > 0)
  return {line,column}

def main (args : List String) : IO UInt32 := do
  let usage := "lean --run tools/OwnerOrigin.lean SOURCE PROVIDER CALLER ACTUAL_LINE:COL PAYLOAD_LINE:COL"
  if args == ["--help"] then IO.println usage; return 0
  let [source,provider,caller,actual,payload] := args | IO.eprintln usage; return 2
  let some actual := readSite actual | IO.eprintln usage; return 2
  let some payload := readSite payload | IO.eprintln usage; return 2
  try
    let result ← Surface.Authoring.OwnerOrigin.query source provider caller actual payload
    IO.println result.compress
    return 0
  catch error =>
    IO.eprintln error.toString
    return 1
