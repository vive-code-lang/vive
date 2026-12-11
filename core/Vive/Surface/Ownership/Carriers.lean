-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Ownership.Shape
import Vive.Source.Syntax

namespace Vive.Surface.Ownership

/-- The same field layout drives both the private nominal declaration and every
    pack, unpack, inject and match. Owned fields are always one physical place. -/
def carriers (env : TypeEnv) (ty : Ty) : Array String :=
  if let some storage := coreType? env ty then #[storage]
  else Array.replicate (env.width ty) "word"

/-- A type can occur in many fields and signatures. Sort each linear root
    once by spelling to keep generated names independent of hash table order. -/
private def carrierRoots (env : TypeEnv) : List (String × Ty) := Id.run do
  unless env.hasOwners do return []
  let mut roots : Std.HashSet Ty := {}
  for (name,fields) in env.records do
    roots := roots.insert (.named name)
    for (_,ty) in fields do roots := roots.insert ty
  for (name,arms) in env.sums do
    roots := roots.insert (.named name)
    for (_,fields) in arms do
      for ty in fields do roots := roots.insert ty
  for (_,sig) in env.signatures do
    roots := roots.insert sig.result
    for (_,ty) in sig.params do roots := roots.insert ty
  let named := (roots.toList.filter env.isLinear).map fun ty => (ty.spelling,ty)
  return named.mergeSort (fun a b => a.1 ≤ b.1)

/-- Allocate every generated physical name once for the compilation. A legal
    source or provider declaration can have exactly the emitter's preferred name. -/
def reserveCarriers (env : TypeEnv) (reserved : Std.HashSet String) (owner : Option String) : TypeEnv := Id.run do
  let mut used := reserved
  let mut names := env.privateCarriers
  let mut order := carrierRoots env
  while !order.isEmpty do
    let (spelling,ty) := order.head!
    order := order.tail!
    if let .result ok bad := ty then order := (ok.spelling,ok) :: (bad.spelling,bad) :: order
    if names.contains spelling || env.ownerTypes.contains spelling || env.isResource ty then continue
    if env.hasResident ty then continue
    let some suggested := suggestedCoreType env ty | continue
    -- Independent lexical closures may implement the same source type.
    -- A private representation belongs to one such compilation unit.
    let base := owner.elim suggested (fun n => s!"_surface_type_{Identifier.component n}_{names.size}")
    let mut serial := 0
    let mut name := base
    while used.contains name || env.declared name || env.signatures.contains name do
      serial := serial+1
      name := base ++ "_" ++ toString serial
    names := names.insert spelling name
    used := used.insert name
  return {env with privateCarriers := names}

private def schema (env : TypeEnv) (xs : Array Ty) : List String :=
  (xs.flatMap (carriers env)).toList.zipIdx.map fun (ty,i) => "m" ++ toString i ++ ":" ++ ty

/-- Private constructed nominals belong to the Surface unit. Provider-owned raw
    resources and stored variants keep their checked Core identity. -/
def declarations (m : CheckedModule) : Array Source.Declaration := Id.run do
  let env := m.types
  unless env.hasOwners do return #[]
  let mut declarations := #[]
  let mut visited : Std.HashSet String := {}
  let mut work := (env.records.toList.map fun (n,_) => Ty.named n) ++
    (env.sums.toList.map fun (n,_) => Ty.named n)
  -- A provider can deliver a Result on two physical exits, with no
  -- stored variant. Emit storage for implemented frames and local receipts.
  for f in m.functions do
    let .function fn := f.decl.value | continue
    unless fn.body matches .statements .. | .framed .. do continue
    work := f.result :: work
    for (_,ty) in f.params do work := ty :: work
    for (_,ty) in f.bindings do
      if ty matches .result .. then work := ty :: work
  while !work.isEmpty do
    let ty := work.head!
    work := work.tail!
    let some storage := coreType? env ty | continue
    if visited.contains storage then continue
    visited := visited.insert storage
    if env.isResource ty || env.ownerTypes.contains ty.spelling then continue
    let fields := env.fields ty
    work := (fields.map (·.2)).toList ++ work
    let header ← if !fields.isEmpty then pure (["private","resource",storage] ++ schema env (fields.map (·.2)))
      else do
        let arms := env.alternatives ty
        if arms.isEmpty then continue
        work := (arms.flatMap (·.2)).toList ++ work
        let alternatives := arms.toList.map fun (tag,payload) => tag :: schema env payload
        pure (["private","variant",storage,"="] ++ (alternatives.intersperse ["|"]).flatten)
    declarations := declarations.push {header := {number := 1,content := header}}
  return declarations

end Vive.Surface.Ownership
