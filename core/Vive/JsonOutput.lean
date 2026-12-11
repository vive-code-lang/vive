-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.JsonOutput.Value
import Std.Data.TreeMap.Basic

/-! Text rendering for checked compiler reports. -/
namespace Vive.JsonOutput

private def quoteString (s : String) : String :=
  let escaped := s.foldl (init := "\"") fun out c =>
    if c == '"' || c == '\\' then (out.push '\\').push c
    else if c == '\n' then out ++ "\\n"
    else if c == '\x0d' then out ++ "\\r"
    else if c.toNat < 32 then
      ((out ++ "\\u00").push (c.toNat / 16).digitChar).push (c.toNat % 16).digitChar
    else out.push c
  escaped.push '"'

private partial def format (compact : Bool) : Value → Std.Format
  | .null => "null"
  | .boolean b => toString b
  | .number n => toString n
  | .string s => quoteString s
  | .array xs => container "[" "]" (xs.map (format compact))
  | .object xs => container "{" "}" <| (Std.TreeMap.ofList xs).toList.reverse.map fun (k,v) =>
    let key := Std.Format.text (quoteString k ++ ":")
    if compact then key ++ format compact v else .group (key ++ .line ++ format compact v)
where
  container (left right : String) (items : List Std.Format) : Std.Format :=
    let sep := Std.Format.text ","
    let body := Std.Format.joinSep items (if compact then sep else sep ++ .line)
    if compact then .text left ++ body ++ .text right else Std.Format.bracket left body right

def Value.pretty (v : Value) := (format false v).pretty 80
def Value.compress (v : Value) := (format true v).pretty

end Vive.JsonOutput
