-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.ABI
import Vive.Compiler.Package.Workers
import Vive.Core.Foreign.Origins
import Vive.Core.KeyLower

/-! Assign archive identities to the selected concrete workers. A
    derived key keeps its operation and type label. Worker names depend on
    their original bindings and selected providers, independently of
    the numbers assigned when specializing a particular entry. -/
namespace Vive.Compiler.Package
open Core

def Assignment.ofDecl (records : List Record) (providers : Std.HashMap String (List String))
    (inst : ProcInstance) (original q : CheckedProc) : Assignment :=
  let name := q.decl.name
  let selected := (providers.getD name []).mergeSort
  let symbol := workerSymbol records original inst (if inst.types.isEmpty then [] else selected)
  ⟨name,inst,symbol,selected,(suppliedLeaf records q.decl).isNone,Foreign.hostOwners records q.decl⟩

structure WorkerOrigins where
  records : List Record
  links : Option (Std.HashMap String ProcInstance)
  originals : Std.HashMap String CheckedProc
  providers : Std.HashMap String (List String)

def WorkerOrigins.build (p : Checked) (named : List (ProcInstance × String))
    (providers : Std.HashMap String (List String)) : WorkerOrigins :=
  let links := if named.isEmpty then none else some (Std.HashMap.ofList (named.map fun (i,n) => (n,i)))
  ⟨p.records,links,p.proceduresByName,providers⟩

def WorkerOrigins.identify (o : WorkerOrigins) (n : String) : Option ProcInstance :=
  match o.links with
  | none => some ⟨n,[]⟩
  | some links => links[n]?

def WorkerOrigins.resolve (o : WorkerOrigins) (q : CheckedProc) : Option Assignment := do
  let inst ← o.identify q.decl.name
  let original ← o.originals[inst.name]?
  return Assignment.ofDecl o.records o.providers inst original q

def Workers.prepare (p : Checked) (roots trusted : List String) (archive : Std.HashSet String) : Result Workers := do
  -- Shared symbols must reify with the same layout regardless of which
  -- other roots the request includes.
  let (g,named) ← p.specializeRoots roots
  checkForeignOrigins g trusted
  checkNativeOrigins g trusted
  let providers ← selectedProviders p named
  let origins := WorkerOrigins.build p named providers
  let index := WorkerIndex.build g origins.resolve archive
  let graph := index.rename g
  return ⟨graph,graph.proceduresByName,graph.proceduresByName_eq,index,named⟩

end Vive.Compiler.Package
