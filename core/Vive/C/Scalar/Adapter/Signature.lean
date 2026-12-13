-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Function
import Vive.Identifier

/-! Public wrappers return a status or a guarded result struct.
    Scalar, view, object and mapped wrappers supply different parameter
    grammars and read the body beginning just after the opening brace. -/
namespace Vive.C.Scalar.Parser

private def publicHead (parameter : TokenReader α) (tag : Option String) (ts : Tokens) :
    Option (String × List α × Tokens) := do
  let ts := match ts with | .name "static" :: .name "inline" :: tail => tail | _ => ts
  let ts ← match tag,ts with
    | none,.name "bool" :: tail => some tail
    | some expected,.name "struct" :: .name actual :: tail => if expected == actual then some tail else none
    | _,_ => none
  let (name,params,.symbol "{" :: rest) ← functionHeadWith parameter ts | none
  return (name,params,rest)

def adapterStart (text : String) : Option (String × List Variable × Tokens) := do
  publicHead (variable? .ordinary) none (← Lexer.functionTokens text)

namespace Tuple

structure ResultType where
  macroName : String
  tag : String
  fields : List Variable
  refused : Bool := false

/-- Read the guarded result struct before the function definition. -/
def declaration (text : String) : Option (Option ResultType × Tokens) := do
  let lines := (text.dropPrefix? "#ifndef ").map (·.toString.splitOn "\n")
  let some (macroName :: second :: rest) := lines | return (none,← Lexer.functionTokens text)
  guard (second == "#define " ++ macroName)
  let (header, "#endif" :: body) := rest.span (· != "#endif") | none
  let tokens ← Lexer.tokenize (String.intercalate "\n" header)
  let .name "struct" :: .name tag :: .symbol "{" :: .name "bool" :: .name "ok" :: .symbol ";" :: rest := tokens | none
  let (refused,rest) := match rest with
    | .name "bool" :: .name "refused" :: .symbol ";" :: tail => (true,tail)
    | _ => (false,rest)
  let (fields,[.symbol "}", .symbol ";"]) := localDecls rest | none
  let flags := if refused then ["ok","refused"] else ["ok"]
  guard (Lexer.identifier tag && allDistinct (flags ++ fields.map Variable.name))
  return (some ⟨macroName,tag,fields,refused⟩, ← Lexer.functionTokens (String.intercalate "\n" body))

/-- A struct result must be the one guarded for this symbol. -/
def functionWith (parameter : TokenReader α) (text : String) (marked := false) :
    Option (Option ResultType × String × List α × Tokens) := do
  let (result,ts) ← declaration text
  guard (marked || !result.any (·.refused))
  let (name,params,ts) ← publicHead parameter (result.map ResultType.tag) ts
  if let some d := result then guard (d.macroName == "VV_RESULT_TYPE_" ++ name)
  return (result,name,params,ts)

def signature (text : String) := functionWith (variable? .ordinary) text

end Tuple
end Vive.C.Scalar.Parser
