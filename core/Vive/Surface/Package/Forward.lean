-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Resolve
import Vive.Surface.Resolve.Contracts

/-! Physical forwarding links local definitions against imported shared
    signatures and generates calls to immediate qualified targets. -/
namespace Vive.Surface.Package

namespace Forwarding

abbrev Units := Array (String × ParsedModule)

def request? (d : Decl) : Option (String × String) :=
  match d.value with
  | .function {body := .forwarding t _,..} => some (d.name.text,t.text)
  | _ => none

def requests (units : Units) := units.flatMap fun (_,m) => m.declarations.filterMap request?

def owner (file : String) (m : ParsedModule) : Resolve.Scope := ⟨⟨file,file,"",m⟩,{},{}⟩

def addUnit (table : Resolve.Declarations) (unit : String × ParsedModule) : Resolve.Declarations :=
  let ctx := owner unit.1 unit.2
  unit.2.declarations.foldl (fun ds d => ds.insert d.name.text ⟨d,ctx⟩) table

def external (s : Scope) (m : Interface) (n : String) : Result Decl := do
  let member := m.members[n]!
  let f : FunctionDecl := {params := member.params,result := some member.result,effects := some member.effects}
  let fn ← resolvedFn ⟨s,m,m.path,{}⟩ f
  let name := {member.name with text := memberName m.package m.name n}
  return {name,isPublic := member.public,value := .function fn}

def addModule (s : Scope) (ds : Resolve.Declarations) (m : Interface) : Result Resolve.Declarations :=
  let ctx := owner m.path {name := textToken m.name,imports := #[],declarations := #[]}
  m.order.foldlM (fun entries n => do
    let key := memberName m.package m.name n
    if entries.contains key then return entries
    return entries.insert key ⟨← external s m n,ctx⟩) ds

def declarations (units : Units) (s : Scope) : Result Resolve.Declarations :=
  s.modules.foldM (init := units.foldl addUnit {}) fun ds _ m => addModule s ds m

def resolve (headers : Std.HashMap String FunctionType) (table : Resolve.Declarations) (st : Resolve.ForwardState) (edge : String × String) : Result Resolve.ForwardState := do
  unless table.contains edge.2 do throw s!"unknown forwarding target {edge.2}"
  Resolve.resolveRequest (.shared headers) table st edge.1

def install (st : Resolve.ForwardState) (unit : String × ParsedModule) : String × ParsedModule :=
  (unit.1,{unit.2 with declarations := unit.2.declarations.map (Resolve.forwardedDecl st)})

end Forwarding

def resolveForwards (units : Forwarding.Units) (scope : Scope) (headers : Std.HashMap String FunctionType) : Result Forwarding.Units := do
  let requests := Forwarding.requests units
  if requests.isEmpty then return units
  let entries ← Forwarding.declarations units scope
  let state ← requests.foldlM (Forwarding.resolve headers entries) {}
  return units.map (Forwarding.install state)

end Vive.Surface.Package
