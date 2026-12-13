-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json.Printer

namespace Vive.Surface.Driver
open Lean

/-- Sort object keys while preserving declaration order in arrays. The
    CLI reply and its semantic fingerprint share compact UTF-8 JSON. -/
private partial def writeApi (out : String) : Json → String
  | .obj fields =>
    let (out, _) := fields.fold (fun (acc, first) k v =>
      let acc := if first then acc else acc.push ','
      (writeApi ((Json.renderString k acc).push ':') v, false)) (out.push '{', true)
    out.push '}'
  | .arr entries =>
    let (out, _) := entries.foldl (fun (acc, first) v =>
      (writeApi (if first then acc else acc.push ',') v, false)) (out.push '[', true)
    out.push ']'
  | .str text => Json.renderString text out
  | .num n => out ++ n.toString
  | .bool b => out ++ toString b
  | .null => out ++ "null"

def canonicalJson (j : Json) := writeApi "" j

end Vive.Surface.Driver
