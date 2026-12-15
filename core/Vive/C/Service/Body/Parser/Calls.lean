-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.MemberNames
import Vive.C.Service.Body.Parser.Pieces
import Vive.C.Storage.Parser.Expression

/-! Resolve emitted data arguments and array-of-bank-pointer forms,
including directly passed arrays and tails. A scoped call can save
the caller's channel observation and test a negative fault status. -/
namespace Vive.C.Service.Body.Parser
open Mapped.Body (Vars)
open Read (skip after accept named)
open Scalar.Parser (jump)

def banks : Parse Banks
  | .name "banks" :: ts => some (.tail 0,ts)
  | .name "NULL" :: ts => some (.vector [],ts)
  | .symbol "(" :: .name "banks" :: .symbol "+" :: .number n :: .symbol ")" :: ts => some (.tail n,ts)
  | ts => (Banks.vector <$> after "(struct vive_row *[]) {" (Scalar.TokenReader.commaList "}" bank)) ts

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

def workerName (name : String) := (unscoped name).startsWith "vv_rt_p_" || name.startsWith "p_"

def callArgs (vs : Vars) (fn : String) : Parse Call := do
  guard (workerName fn)
  let rows ← optional banks
  if rows.isSome then
    unless ← accept "," do guard ((← get).head? == some (.symbol ")"))
  let args ← Scalar.TokenReader.arguments (actual vs)
  return {symbol := fn,rows := rows.getD .none,args,yes := "",no := ""}

def callHead (vs : Vars) : Parse Call
  | .name fn :: .symbol "(" :: ts => callArgs vs fn ts
  | _ => none

private def sides (action : Call) : Parse Last := do
  return .invoke {action with yes := ← jump, no := ← jump}

private def checkedCall (id : String) (call : Call) : Parse Last := do
  if call.restoreFIFO then skip "vive_channel_local = saved;"
  if let some (yes,no,bad,.symbol "}" :: rest) := Scalar.Parser.signedJumps id (← get) then
    guard (id == "status")
    set rest
    return .invoke {call with yes,no,fault := some bad}
  guard ((← after "if (" named) == id)
  after ")" (sides call) <* skip "}"

private def savedCall (vs : Vars) : Parse Last := do
  let restoreFIFO ← accept "struct vive_channel_observation saved = vive_channel_local;"
  let id ← (skip "bool ok =" *> pure "ok") <|> (skip "int status =" *> pure "status")
  let call ← callHead vs <* skip ";"
  checkedCall id {call with restoreFIFO}

private def returned (vs : Vars) : Parse Last := do
  let site ← callHead vs <* skip ";"
  return .invoke {site with tail := true}

def invocation (vs : Vars) : Parse Last
  | .name "if" :: .symbol "(" :: ts => do
    let (site,.symbol ")" :: ts) ← callHead vs ts | none
    sides site ts
  | .name "return" :: ts => returned vs ts
  | .symbol "{" :: .name "return" :: ts => (returned vs <* skip "}") ts
  | .symbol "{" :: ts => savedCall vs ts
  | ts => do
    let (site,.symbol ";" :: ts) ← callHead vs ts | none
    let (dst,ts) ← jump ts
    return (.invoke {site with yes := dst,no := dst},ts)

end Vive.C.Service.Body.Parser
