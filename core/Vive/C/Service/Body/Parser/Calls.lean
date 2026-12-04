-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Parser.Pieces
import Vive.C.Storage.Parser.Expression

/-! Resolve emitted data arguments and array-of-bank-pointer forms,
including directly passed arrays and tails. A scoped call can save
the caller's channel observation and test a negative fault status. -/
namespace Vive.C.Service.Body.Parser
open Mapped.Body (Vars)
open Scalar (Tokens)
open Scalar.Parser (jump)

private def vector : Nat → Parse (List Nat)
  | 0,_ => none
  | n+1,ts => do
    let (x,ts) ← bank ts
    match ts with
    | .symbol "}" :: ts => return ([x],ts)
    | .symbol "," :: ts =>
      let (xs,ts) ← vector n ts
      return (x::xs,ts)
    | _ => none

def banks : Parse Banks
  | .name "banks" :: ts => some (.tail 0,ts)
  | .name "NULL" :: ts => some (.vector [],ts)
  | .symbol "(" :: .name "banks" :: .symbol "+" :: .number n :: .symbol ")" :: ts => some (.tail n,ts)
  | .symbol "(" :: .name "struct" :: .name "vive_row" :: .symbol "*" :: .symbol "[" :: .symbol "]" :: .symbol ")" :: .symbol "{" :: ts => do
    let (rows,ts) ← vector ts.length ts
    return (.vector rows,ts)
  | _ => none

def actual (vs : Vars) : Parse Actual := fun ts => do
  if let some (i,rest) := pointer vs ts then
    if rest.head? == some (.symbol ",") || rest.head? == some (.symbol ")") then return (.reference i,rest)
  if let .symbol "&" :: _ := ts then
    let (x,rest) ← Storage.Parser.expression ts
    return (.projected x,rest)
  if let some (i,rest) := slot vs ts then
    if vs.type? i != some .word && (rest.head? == some (.symbol ",") || rest.head? == some (.symbol ")")) then
      return (.read i,rest)
  if let some (x,rest) := Storage.Parser.expression ts then
    if x matches .field .. | .index .. then return (.projected x,rest)
  let (e,ts) ← expression ts
  return (.value e,ts)

private def arguments (vs : Vars) : Parse (List Actual)
  | .symbol ")" :: ts => some ([],ts)
  | ts => Scalar.Parser.parametersWith (actual vs) ts.length ts

def callHead (vs : Vars) : Parse Call
  | .name fn :: .symbol "(" :: tokens => do
    guard (fn.startsWith "vv_p_" || fn.startsWith "p_")
    let (rows,ts) ← match banks tokens with
      | some (rows,.symbol "," :: ts) => some (rows,ts)
      | some (rows,.symbol ")" :: ts) => some (rows,.symbol ")" :: ts)
      | none => some (.none,tokens)
      | _ => none
    let (args,ts) ← arguments vs ts
    return ({symbol := fn,rows,args,yes := "",no := ""},ts)
  | _ => none

private def negative (id : String) : Parse String
  | .name "if" :: .symbol "(" :: .name v :: .symbol "<" :: .number 0 :: .symbol ")" :: ts =>
    if id == v then jump ts else none
  | _ => none

private def sides (action : Call) (ts : Tokens) : Option (Call × Tokens) := do
  let (yes,ts) ← jump ts
  let (no,ts) ← jump ts
  return ({action with yes,no},ts)

private def savedCall (vs : Vars) (ts : Tokens) : Option (Last × Tokens) := do
  let (restoreFIFO,ts) := match ts with
    | .name "struct" :: .name "vive_channel_observation" :: .name "saved" :: .symbol "=" :: .name "vive_channel_local" :: .symbol ";" :: rest => (true,rest)
    | _ => (false,ts)
  let .name ty :: .name id :: .symbol "=" :: ts := ts | none
  guard ((ty == "bool" && id == "ok") || (ty == "int" && id == "status"))
  let (call,.symbol ";" :: ts) ← callHead vs ts | none
  let ts ← match restoreFIFO,ts with
    | true,.name "vive_channel_local" :: .symbol "=" :: .name "saved" :: .symbol ";" :: ts => some ts
    | false,ts => some ts
    | _,_ => none
  let (failure,ts) := match negative id ts with
    | some (dst,ts) => (some dst,ts)
    | none => (none,ts)
  guard (failure.isNone || ty == "int")
  let .name "if" :: .symbol "(" :: .name name :: .symbol ")" :: ts := ts | none
  guard (name == id)
  let (site,.symbol "}" :: ts) ← sides {call with fault := failure,restoreFIFO} ts | none
  return (.invoke site,ts)

def invocation (vs : Vars) : Parse Last
  | .name "if" :: .symbol "(" :: ts => do
    let (site,.symbol ")" :: ts) ← callHead vs ts | none
    let (call,ts) ← sides site ts
    return (.invoke call,ts)
  | .name "return" :: ts => do
    let (site,.symbol ";" :: ts) ← callHead vs ts | none
    return (.invoke {site with tail := true},ts)
  | .symbol "{" :: .name "return" :: ts => do
    let (site,.symbol ";" :: .symbol "}" :: ts) ← callHead vs ts | none
    return (.invoke {site with tail := true},ts)
  | .symbol "{" :: ts => savedCall vs ts
  | ts => do
    let (site,.symbol ";" :: ts) ← callHead vs ts | none
    let (dst,ts) ← jump ts
    return (.invoke {site with yes := dst,no := dst},ts)

end Vive.C.Service.Body.Parser
