-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Ownership.Model
import Vive.Source.Syntax

namespace Vive.Surface.Ownership

/-- The same field layout drives both the private nominal declaration and every
    pack, unpack, inject and match. Owned fields are always one physical place. -/
def carriers (env : TypeEnv) (ty : Ty) : Array String :=
  if let some storage := coreType? env ty then #[storage]
  else Array.replicate (env.width ty) "word"

def logicalFields (env : TypeEnv) (ty : Ty) : Array (String × Array Ty) :=
  env.alternatives ty

private def schema (env : TypeEnv) (xs : Array Ty) : List String :=
  (xs.flatMap (carriers env)).toList.zipIdx.map fun (ty,i) => "m" ++ toString i ++ ":" ++ ty

/-- Private constructed nominals belong to the Surface unit. Provider-owned raw
    resources and stored variants keep their checked Core identity. -/
def declarations (env : TypeEnv) : Array Source.Declaration := Id.run do
  let mut declarations := #[]
  let mut visited : Std.HashSet String := {}
  let mut work := (env.records.toList.map fun (n,_) => Ty.named n) ++
    (env.sums.toList.map fun (n,_) => Ty.named n) ++
    (env.signatures.toList.flatMap fun (_,sig) => sig.result :: (sig.params.toList.map (·.2)))
  while !work.isEmpty do
    let ty := work.head!
    work := work.tail!
    let some storage := coreType? env ty | continue
    if visited.contains storage then continue
    visited := visited.insert storage
    if env.isResource ty || env.ownerTypes.contains ty.spelling then continue
    let fields := env.fields ty
    let header ← if !fields.isEmpty then pure (["private","resource",storage] ++ schema env (fields.map (·.2)))
      else do
        let arms := logicalFields env ty
        if arms.isEmpty then continue
        work := (arms.flatMap (·.2)).toList ++ work
        let alternatives := arms.toList.map fun (tag,payload) => tag :: schema env payload
        pure (["private","variant",storage,"="] ++ (alternatives.intersperse ["|"]).flatten)
    declarations := declarations.push {header := {number := 1,words := header}}
  return declarations

end Vive.Surface.Ownership
