-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Archive.Header
import Vive.Surface.Ownership.Model

/-! Publish the checked types and resident loan origins of a package.
    Sealed outcome carriers also guide physical declaration emission. -/
namespace Vive.Surface.Package

structure Publication where
  entries : Array (String × Lean.Json) := #[]
  sealed : Std.HashSet String := {}

namespace Publication

def nominalTypes (m : Interface) := m.types.toList.filterMap fun (n,d) =>
  if d.isPublic then some (Ty.named (memberName m.package m.name n)) else none

def loanOrigins (f : Member) (loans : Array ResidentInput) : Member :=
  let params := loans.foldl (fun (ps : Array ParamDecl) loan =>
    let parent := f.params[loan.parentInput]!.name
    ps.modify loan.residentInput fun p => {p with origin := p.origin <|> some parent}) f.params
  {f with params}

structure Exposed where
  types : List Ty
  members : Std.HashMap String Member

def expose (env : TypeEnv) (m : Interface) (state : Exposed) (n : String) : Exposed := Id.run do
  let member := m.members[n]!
  unless member.public do return state
  let symbol := memberName m.package m.name n
  let sig := env.signatures[symbol]!
  let types := sig.result :: sig.params.toList.map Prod.snd ++ state.types
  let members := match env.residentInputs[symbol]? with
    | some loans => state.members.insert n (loanOrigins member loans)
    | none => state.members
  return {types,members}

def includeCarrier (env : TypeEnv) (state : Std.HashMap String String × Std.HashSet String)
    (t : Ty) : Std.HashMap String String × Std.HashSet String :=
  match Ownership.coreType? env t with
  | none => state
  | some raw =>
    let sealed := if env.isOutcome t && !env.ownerTypes.contains t.spelling then state.2.insert raw else state.2
    (state.1.insert t.spelling raw,sealed)

def header (env : TypeEnv) (m : Interface) (prior : Std.HashSet String) : Interface × Std.HashSet String :=
  let types := nominalTypes m
  let residents := types.foldl (fun residents t =>
    match env.residents[t.spelling]? with
    | some role => residents.insert t.spelling (role.parent.spelling,role.parentInput)
    | none => residents) m.residents
  let visible := m.order.foldl (expose env m) ⟨types,m.members⟩
  let carrier := visible.types.foldl (includeCarrier env) (m.carriers,prior)
  ({m with members := visible.members, carriers := carrier.1, residents},carrier.2)

def add (s : Scope) (env : TypeEnv) (acc : Publication) (m : Interface) : Publication :=
  let (view,sealed) := header env m acc.sealed
  ⟨acc.entries.push (m.origin,view.publish s),sealed⟩

def build (s : Scope) (env : TypeEnv) (modules : Array Interface) := modules.foldl (add s env) {}

def logical (publication : Publication) := Lean.Json.mkObj publication.entries.toList

end Publication
end Vive.Surface.Package
