-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Ownership.Shape

namespace Vive.Surface.Driver

/-- The typed boundary of a checked function or an admitted package member. -/
structure ValueEntry where
  path : String
  name : Token
  params : Array (String × Ty)
  result : Ty

def ValueEntry.ofFunction (fn : CheckedFunction) : ValueEntry :=
  ⟨fn.path,fn.decl.name,fn.params,fn.result⟩

def hasOwner (env : TypeEnv) (ty : Ty) : Bool :=
  (Ownership.coreType? env ty).isSome || env.hasResident ty

def ValueEntry.sourceOnly (fn : ValueEntry) (types : TypeEnv) : Bool :=
  fn.params.any (fun p => hasOwner types p.2) || hasOwner types fn.result

def ValueEntry.checkHost (fn : ValueEntry) (types : TypeEnv) (name : String) : Except String Unit := do
  if fn.sourceOnly types then
    failAt fn.path fn.name.toSite "S_ENTRY"
      s!"{name} has a Source-only signature. Call it from a Vive function that keeps ownership inside the program."

end Vive.Surface.Driver
