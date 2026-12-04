-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Configuration.Syntax
import Vive.C.Service.Runtime.Banking.Source

/-!
# Reading scalar flags and decimal bounds from the C text

Tokenize the argument loop's ASCII string and character literals.
Read each Boolean assignment from its destination field and the
literal assigned to it. The comparison and base of strtoumax
determine the decimal conversion.
-/
namespace Vive.C.Service.Runtime.Configuration

open Vive.Runtime.Service (RunOptions)

namespace Parser
open Scalar (Tokens)
open Scalar.Header
open Runtime.Parser (definition)

private def characters : List String → Option Tokens
  | [piece] => Scalar.Lexer.tokenize piece
  | piece::char::rest => do
    let [c] := char.toList | none
    guard (c.isDigit)
    return (← Scalar.Lexer.tokenize piece) ++ [.number c.toNat] ++ (← characters rest)
  | _ => none

private def literals : List String → Option Tokens
  | [piece] => characters (piece.splitOn "'")
  | piece::raw::rest => do
    guard (raw.startsWith "--" && raw.all (fun c => c.isLower || c == '-'))
    return (← characters (piece.splitOn "'")) ++ [.symbol raw] ++ (← literals rest)
  | _ => none

def tokens (line : String) := literals (line.splitOn "\"")

def decimal (ls : List String) : Option Decimal := do
  let ts ← definition ls "static bool decimal" "const char *text, uint64_t *out" tokens
  let .number lo :: ts ← consume "if (*text <" ts | none
  let .number hi :: ts ← consume "|| *text >" ts | none
  guard (lo < 128 && hi < 128)
  let ts ← consume ") return false; char *end; errno = 0;" ts
  let .number base :: ts ← consume "uintmax_t value = strtoumax(text, &end," ts | none
  complete "); if (*end || errno || value > UINT64_MAX) return false; *out = value; return true; }" ts
  return ⟨lo.toUInt32,hi.toUInt32,base⟩

private def field : Tokens → Option (Bit × Tokens)
  | .name "vive_branch" :: rest => some (.branch,rest)
  | .name "vive_cancel" :: rest => some (.cancel,rest)
  | .name "vive_ack" :: rest => some (.ack,rest)
  | .name "vive_delivered" :: rest => some (.deliver,rest)
  | .name "vive_channel_io_ok" :: rest => some (.channelIO,rest)
  | .name "vive_allocation_policy" :: .symbol "." :: .name "fail_all" :: rest => some (.failAll,rest)
  | .name "vive_allocation_policy" :: .symbol "." :: .name "deny_identity" :: rest => some (.denyIdentity,rest)
  | _ => none

def assignment (tokens : Tokens) : Option (Assignment × Tokens) := do
  let (f,.symbol "=" :: .name val :: .symbol ";" :: rest) ← field tokens | none
  guard (val == "false" || val == "true")
  return ((f,val == "true"),rest)

def initial : Nat → Tokens → List Assignment × Tokens
  | 0,ts => ([],ts)
  | k+1,ts => match assignment ts with
    | none => ([],ts)
    | some (a,more) =>
      let (xs,after_) := initial k more
      (a::xs,after_)
end Parser

end Vive.C.Service.Runtime.Configuration
