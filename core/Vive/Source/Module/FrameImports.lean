-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.DeferredIndex
import Vive.Source.Reachable
import Vive.Surface.ModuleGraph.Data
import Vive.Surface.Frame.SharedRecords

/-! Project the physical imports of a lexical module. Discovery,
    lowering and replay all use the same ordered declarations. -/
namespace Vive.Source
open Vive.Surface (ModuleGraph ParsedModule)

/-- A scalar-only unit has no pending bodies, but its imports still supply
    physical procedures to this file. -/
private def importHeaders (path : String) (u : ParsedModule) : Surface.Frame.Pending :=
  let declarations := u.imports.map fun i =>
    {header := ⟨i.path.line,["import",i.path.text,"as",i.alias.text],some path,i.path.column⟩ : Declaration}
  {unit := {file := some path,declarations}, ordinary := true,sourceModule := some u.name.text}

namespace FrameImports

/-- Reverse imports of namespaces without a frame. Units with frames
    already start the reachability walk and need no edge back to them. -/
def parents (graph : ModuleGraph) : Reachable.Imports :=
  graph.modules.foldl (fun edges u =>
    let owner := u.parsed.name.text
    if graph.frames.contains owner then edges else
      u.parsed.imports.foldl (fun edges dep =>
        edges.alter dep.path.text fun xs => some (owner :: xs.getD [])) edges) {}

def lexicalData (m : ParsedModule) : Bool :=
  m.declarations.all (·.value matches .domain .. | .record .. | .sum ..) && !Surface.Frame.hasPublicProduct m

/-- These declarations are checked in the lexical graph. Reopening
    the file as a physical entry would require a nonexistent worker. -/
def valueData (graph : ModuleGraph) : Reachable.Paths :=
  let physical := Core.deferredIndex fun _ => Reachable.visit (parents graph) {} graph.frames.keys
  graph.modules.foldl (fun data u =>
    let n := u.parsed.name.text
    if !graph.frames.contains n && lexicalData u.parsed && !physical.get.contains n then data.insert n
    else data) {}

def keep (data : Reachable.Paths) (d : Declaration) : Bool :=
  match d.words with
  | ["import",name,"as",_] => !data.contains name
  | _ => true

end FrameImports

def frameRoot (graph : ModuleGraph) : Surface.Frame.Pending :=
  let root := graph.modules[0]!
  let frame := match graph.frames[graph.root]? with
    | some frame => frame
    | none => importHeaders root.path root.parsed
  let frame := Surface.Frame.visibleProducts frame root.parsed
  if root.parsed.imports.isEmpty || !graph.checksValues then frame else
    let data := FrameImports.valueData graph
    if data.isEmpty then frame else
      {frame with unit := {frame.unit with declarations := frame.unit.declarations.filter (FrameImports.keep data)}}

end Vive.Source
