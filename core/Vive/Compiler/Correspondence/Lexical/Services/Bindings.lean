-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.NameIndex
import Vive.Compiler.Correspondence.Selection.Instances
import Vive.Core.IR.Program

/-! A private procedure may acquire a module-specific suffix before
    specialization. Resolve its lexical name within its own origin
    when proposing the corresponding worker. -/
namespace Vive.Compiler.Correspondence.Lexical.Services
open Core

def unqualified (inst : ProcInstance) : ProcInstance :=
  {inst with name := (inst.name.splitOn "@").head!}

def originals (named : Selection.Names) : Analysis.NameIndex ProcInstance :=
  let mapping := Std.HashMap.ofList (named.map Prod.swap)
  ⟨fun key => mapping.getD key ⟨key,[]⟩⟩

def bindings (origin : String) (g : Checked) (named : Selection.Names) : Selection.Names × Selection.Names := Id.run do
  let lookup := originals named
  let mut local_ := named
  let mut supplied := named
  for q in g.procs do
    let key := q.decl.name
    let n := lookup.get key
    if !n.name.contains '@' then continue
    let alias := (unqualified n,key)
    if q.decl.origin == origin then local_ := alias :: local_ else supplied := alias :: supplied
  return (local_,supplied)

end Vive.Compiler.Correspondence.Lexical.Services
