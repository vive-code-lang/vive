-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Provider
import Vive.Surface.Types

namespace Vive.Surface.Provider

abbrev Owners := Std.HashMap String Core.Ty

/-- Resolved symbols keep the file of their authored declaration. -/
abbrev Sites := Std.HashMap String (String × Decl)

def located (path : String) (name : Token) : Except String α → Except String α
  | .error why => failAt path name.toSite "S_LIBRARY" why
  | .ok a => .ok a

def physical (env : TypeEnv) (owners : Owners) (t : Ty) : Except String Core.Ty := do
  if env.isScalar t then return .word
  match t with
  | .view .bytes => return .bytes
  | .view .mutableBytes => return .mutbytes
  | .view .words => return .span
  | .host n => return .host (.record n)
  | .named n =>
    if let some ty := owners[n]? then return ty
    throw s!"unsupported provider value type '{t}'"
  | _ => throw s!"unsupported provider value type '{t}'"

def singleton (env : TypeEnv) (ts : Array Ty) : Option Nat := do
  let #[t] := ts | none
  let d ← env.domain t
  guard (d.lower == d.upper)
  return (d.lower % (2^64)).toNat

def Catalog.target (c : Catalog) (d : Decl) (body : FunctionBody) : Except String (String × Procedure) := do
  match body with
  | .provider name args =>
    unless args.all (·.text == "word") do throw "explicit provider instances require word type arguments"
    c.select name.text (Array.replicate args.size .word)
  | _ => c.select ((d.name.text.splitOn ".").getLastD d.name.text)

private def ownerType (c : Catalog) (t : Core.Ty) : Except String Core.Ty := do
  match t with
  | .buf .word => return t
  | .named name args =>
    let n ← c.findNominal name
    unless !n.hostOwned && !n.constructible && n.anchor.isNone && n.pairedRoots?.isNone &&
        args.length == n.params.length && args.all (· == .word) do
      throw s!"{name}: expected an opaque closed ordinary Core nominal"
    return t
  | _ => throw s!"'{t.spelling}' is not a supported closed owner"

private def finalizerCarrier (c : Catalog) (decl : Decl) (body : FunctionBody) :
    Except String Core.Ty := do
  let (_,p) ← c.target decl body
  let [f] := p.formals.filter (·.entry) | throw s!"{p.name}: finalizer must have one live owner"
  unless !f.ok && !f.err && !hasLoan f do throw s!"{p.name}: finalizer must consume its owner on both exits"
  ownerType c f.ty

def resourceTypes (c : Catalog) (env : TypeEnv) (decls : Sites)
    (root : String × ParsedModule) (seed : Owners := {}) : Except String Owners := do
  let mut owners := seed
  for (name,drop?) in env.resources do
    if env.residents.contains name || owners.contains name then continue
    if let some (path,d) := drop?.bind (decls[·]?) then
      if let .function {body := body@(.provider target _), ..} := d.value then
        owners := owners.insert name (← located path target (finalizerCarrier c d body))
        continue
    -- A Source-only resource need not be exported by the provider.
    let physicalName := (name.splitOn ".").getLastD name
    if c.nominals.contains physicalName || c.nominalErrors.contains physicalName then
      let (path,site) := (decls[name]?.map fun (p,d) => (p,d.name)).getD (root.1,root.2.name)
      owners := owners.insert name (← located path site (ownerType c (.named physicalName [])))
  return owners

end Vive.Surface.Provider
