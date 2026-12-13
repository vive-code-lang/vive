-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Dispatch
import Vive.C.Views.Search.Syntax
import Vive.C.Preprocessor.Projection

/-!
# Reading the generated helper bundle

A definition string can include several aliases and the following
workers' prototypes. Each search alias is bound to its actual parsed
entry. Both optimization profiles use the byte-view worker reader,
including its scope rules for locals in the memchr block. Worker
headers must agree with their preceding declarations.
-/
namespace Vive.C.Views.Search

namespace Parser

private def workers (entry : String) (proto bodies : List String) (fast : Bool) : Option (List Worker) := do
  let functions ← bodies.mapM fun body => do
    let text ← Preprocessor.Projection.select fast body
    let line := text.takeWhile (· != '\n')
    guard (line.endsWith " {" && proto.contains (line.dropRight 2 ++ ";"))
    let ⟨worker,none⟩ ← Views.Parser.callable text | none
    return worker
  guard (decide (functions.map (·.name)).Nodup)
  guard (functions.any (·.name == entry))
  return functions

def bundle (text : String) : Option Kernel := do
  let decl::parts := text.splitOn "\nstatic " | none
  let [name,entry] := decl.splitOn " " | none
  guard (known name && name.endsWith "_entry" && Scalar.Lexer.identifier name)
  let stem := name.dropRight "entry".length ++ "p_"
  let here := (parts.takeWhile (·.startsWith ("inline bool " ++ stem))).map (fun p => "static " ++ p.trimRight)
  let proto := here.takeWhile (·.endsWith ";")
  let bodies := here.drop proto.length
  guard (proto.length == bodies.length)
  let functions ← workers entry proto bodies false
  let optimized ← if bodies.any Preprocessor.Projection.relevant then
    (workers entry proto bodies true).map some else some none
  return ⟨name,entry,functions,optimized⟩

private def segments (text : String) :=
  if Scalar.Preprocessor.hasDirective (·.startsWith "#define ") text then
    (("\n" ++ text).splitOn "\n#define ").drop 1 else []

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
