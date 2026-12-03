-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Contracts
import Vive.Surface.Package.Resolve

namespace Vive.Surface.Package

/-- A bodyless declaration of a shared callable constrains the actual
    implementation. The implementation itself binds its local formals. -/
structure Prototype where
  owner : Interface
  path : String
  member : Member

namespace Prototype

def candidate? (m : Interface) (d : Decl) : Option FunctionDecl := do
  let .function f := d.value | none
  let .signature := f.body | none
  guard (f.typeParameters.isEmpty && m.members.contains d.name.text)
  return f

def check (s : Scope) (env : TypeEnv) (p : Prototype) : Result Unit := do
  let expected ← resolvedSignature s p.owner p.member
  let key := memberName p.owner.package p.owner.name p.member.name.text
  p.member.checkImplementation p.path expected env.signatures[key]? (env.residentInputs.getD key #[])

end Prototype
end Vive.Surface.Package
