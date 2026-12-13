-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json
import Vive.Surface.Token

/-! Source tooling observes the parsed syntax directly. A span contains its first and last
    authored tokens, including delimiters; a site uses one-based Unicode character columns. -/
namespace Vive.Surface.SyntaxJson
open Lean

def site (s : Site) : Json := Json.mkObj [("line",toJson s.line),("column",toJson s.column)]

def token (t : Token) : Json :=
  (site t.toSite).setObjVal! "text" (toJson t.text)

def span (s : Token × Token) : Json := .arr #[token s.1,token s.2]

end Vive.Surface.SyntaxJson
