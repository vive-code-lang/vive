-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Parser
import Vive.C.Views.Search.Memchr

/-!
# Reading the generated helper bundle

A definition string can include several aliases and the following
workers' prototypes. Each search alias is bound to its actual parsed
entry. Worker headers must agree with their preceding declarations.
-/
namespace Vive.C.Views.Search

namespace Parser

def parseFunction (text : String) : Option Function := do
  let (plain,fast) ← Fast.split? text
  return ⟨← Views.Parser.worker plain,fast⟩

def bundle (text : String) : Option Kernel := do
  let decl::parts := text.splitOn "\nstatic " | none
  let [name,entry] := decl.splitOn " " | none
  guard (known name && name.endsWith "_entry" && Scalar.Lexer.identifier name)
  let stem := name.dropRight "entry".length ++ "p_"
  let here := (parts.takeWhile (·.startsWith ("inline bool " ++ stem))).map (fun p => "static " ++ p.trimRight)
  let proto := here.takeWhile (·.endsWith ";")
  let bodies := here.drop proto.length
  guard (proto.length == bodies.length)
  let functions ← bodies.mapM fun body => do
    let line::_ := body.splitOn "\n" | none
    guard (line.endsWith " {" && proto.contains (line.dropRight 2 ++ ";"))
    parseFunction body
  guard (decide (functions.map (·.worker.name)).Nodup)
  guard (functions.any (·.worker.name == entry))
  return ⟨name,entry,functions⟩

private def segments (text : String) :=
  if text.contains '#' then (("\n" ++ text).splitOn "\n#define ").drop 1 else []

def kernels (definitions : List String) : List Kernel :=
  definitions.flatMap fun text => (segments text).filterMap bundle

theorem issued (hit : k ∈ kernels defs) :
    ∃ text ∈ defs, ∃ segment ∈ (("\n" ++ text).splitOn "\n#define ").drop 1, bundle segment = some k := by
  obtain ⟨text,mem,hit⟩ := List.mem_flatMap.mp hit
  obtain ⟨part,h,eq⟩ := List.mem_filterMap.mp hit
  unfold segments at h
  split at h
  · exact ⟨text,mem,part,h,eq⟩
  · contradiction

end Parser

end Vive.C.Views.Search
