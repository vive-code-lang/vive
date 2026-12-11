-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Source.Targets

namespace Vive.Compiler.Correspondence
open Core

/-- A private symbol is bound in its defining module. The suffix
    assigned by the linker cannot appear in a source identifier. -/
structure Definitions where
  locals : Std.HashMap (String × String) String := {}
  publics : Std.HashMap String String := {}
  members : Std.HashSet (String × String) := {}
  peers : Std.HashMap (String × String) (Option Proc) := {}

private def lexicalName (symbol : String) :=
  Source.Targets.name ((symbol.splitOn "@").head!)

def Definitions.index (p : Checked) : Definitions :=
  p.procs.foldr (fun q names =>
    let d := q.decl
    let n := lexicalName d.name
    let members := d.linkageOrigin.elim names.members fun owner => names.members.insert (owner,d.name)
    let peers := d.peer?.elim names.peers fun file =>
      names.peers.insert (file,n) (if names.peers.contains (file,n) then none else some d)
    {locals := names.locals.insert (d.origin,n) d.name, members, peers,
     publics := if d.isPrivate then names.publics else names.publics.insert d.name d.name}) {}

def Definitions.resolve (names : Definitions) (origin n : String) :=
  names.locals[(origin,n)]? <|> names.publics[n]?

/-- Everything that can change a worker's lexical name resolution. -/
structure Definitions.Caller where
  origin : String
  issuedIn : Option String
  owner : Option String
  self? : Option (String × String)
  deriving DecidableEq, Hashable

def Definitions.Caller.of (d : Proc) : Definitions.Caller :=
  let self? := (floatInstance? d.name).map fun (family,_) => (lexicalName family,d.name)
  ⟨d.origin,d.issuedIn,d.linkageOrigin,self?⟩

private def Definitions.granted? (names : Definitions) (caller : Definitions.Caller) (name : String) : Option String := do
  let target ← (names.peers[(caller.origin,name)]?).join
  guard (target.grants ⟨caller.origin,caller.issuedIn⟩)
  return target.name

/-- A module can use its own linked members across files. A float
    implementation resolves its own family to its concrete worker. -/
def Definitions.member (names : Definitions) (caller : Definitions.Caller) (key : String) : Option String := do
  if let some (self,worker) := caller.self? then
    if key == self then return worker
  names.resolve caller.origin key <|> names.granted? caller key <|> do
    let owner ← caller.owner
    guard (names.members.contains (owner,key))
    return key

end Vive.Compiler.Correspondence
