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

private def Definitions.granted? (names : Definitions) (caller : Proc) (name : String) : Option String := do
  let target ← (names.peers[(caller.origin,name)]?).join
  guard (target.grants caller.layoutSite)
  return target.name

/-- Private interface members can be implemented in separate files of
    one logical module. Only the module's exact linked spelling crosses
    that file boundary. Each float implementation retains its own
    copy of the family's source declaration. -/
def Definitions.member (names : Definitions) (d : Proc) : String → Option String :=
  let lookup := fun key => names.resolve d.origin key <|> names.granted? d key <|> do
    let owner ← d.linkageOrigin
    guard (names.members.contains (owner,key))
    return key
  match floatInstance? d.name with
  | none => lookup
  | some (family,_) =>
    let self := lexicalName family
    fun key => if key == self then some d.name else lookup key

end Vive.Compiler.Correspondence
