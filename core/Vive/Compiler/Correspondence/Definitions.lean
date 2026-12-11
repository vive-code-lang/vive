-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend
import Vive.Compiler.Correspondence.Selection
import Vive.Core.Check.Arguments

namespace Vive.Compiler.Correspondence
open Core

/-- A private symbol is bound in its defining module. The suffix
    assigned by the linker cannot appear in a source identifier. -/
structure Definitions where
  locals : Std.HashMap (String × String) String := {}
  publics : Std.HashMap String String := {}
  members : Std.HashSet (String × String) := {}
  peers : Std.HashMap (String × String) (Option Proc) := {}

def Definitions.index (p : Checked) : Definitions :=
  p.procs.foldr (fun q names =>
    let d := q.decl
    let n := Source.Targets.name ((d.name.splitOn "@").head!)
    let members := d.linkageOrigin.elim names.members fun owner => names.members.insert (owner,d.name)
    let peers := d.peer?.elim names.peers fun file =>
      names.peers.insert (file,n) (if names.peers.contains (file,n) then none else some d)
    {locals := names.locals.insert (d.origin,n) d.name, members, peers,
     publics := if d.isPrivate then names.publics else names.publics.insert d.name d.name}) {}

def Definitions.resolve (names : Definitions) (origin n : String) :=
  names.locals[(origin,n)]? <|> names.publics[n]?

private def Definitions.granted? (names : Definitions) (caller : Proc) (name : String) : Option String := do
  let target ← (names.peers[(caller.origin,name)]?).join
  guard (target.grants caller.layoutSite)
  return target.name

/-- Private interface members can be implemented in separate files of
    one logical module. Only the module's exact linked spelling crosses
    that file boundary. -/
def Definitions.member (names : Definitions) (d : Proc) (key : String) :=
  names.resolve d.origin key <|> names.granted? d key <|> do
    let owner ← d.linkageOrigin
    guard (names.members.contains (owner,key))
    return key

/-- Keep foreign leaves as external boundaries. Recover their worker
    identities and callback specializations from the defining source. -/
def Definitions.providers (names : Definitions) (modules : List Source.Module) :
    Result (Std.HashMap String Proc) := do
  unless modules.any (fun m => m.declarations.any (·.words.head? == some "foreign")) do return {}
  let declared := modules.map fun m =>
    let declarations := m.declarations.filter fun d => ["foreign","import"].contains (d.words.headD "")
    {m with declarations}
  let (source,_) ← Frontend.packageDeclarations declared modules
  let mut table := {}
  for d in source.program.procs do
    if let some key := names.resolve d.origin d.name then
      table := table.insert key {d with name := key}
  return table

def Definitions.callback (names : Definitions) (p : Checked) (d : Proc) : Result (Option (String × List Ty)) := do
  let some (n,ts) := d.callback | return none
  let some key := names.resolve d.origin n | throw s!"unknown lexical callback '{n}'"
  let target := (← p.procedure key).decl
  let ts ← if !ts.isEmpty || target.params.isEmpty then pure ts else do
    let some actual := d.args.head? | throw "missing callback context"
    let some formal := target.args.head? | throw "missing callback receiver"
    Check.inferredCallTypes key target.params (← Check.inferCallBinding key [] formal.ty actual.ty)
  return some <| (p.methods.target? key ts).elim (key,ts) (fun target => (target,[]))

end Vive.Compiler.Correspondence
