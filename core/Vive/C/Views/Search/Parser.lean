-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Dispatch
import Vive.C.Views.Search.Syntax
import Vive.C.Preprocessor.Projection

/-!
# Reading the generated helper bundle

Each search bundle names its entry directly. Both optimization
profiles use the byte-view worker reader, including its scope rules
for locals in the memchr block. Worker headers must agree with
their preceding declarations.
-/
namespace Vive.C.Views.Search

namespace Parser

private def workers (proto bodies : List String) (fast : Bool) : Option (List Worker) := do
  let functions ← bodies.mapM fun body => do
    let text ← Preprocessor.Projection.select fast body
    let line := text.takeWhile (· != '\n')
    guard (line.endsWith " {" && proto.contains (line.dropRight 2 ++ ";"))
    let ⟨worker,none⟩ ← Views.Parser.callable text | none
    return worker
  guard (decide (functions.map (·.name)).Nodup)
  return functions

def bundle (text : String) : Option Kernel := do
  guard (text.startsWith "static inline bool vv_rt_")
  guard (known ((text.takeWhile (· != '(')).drop "static inline bool ".length))
  let here := ((text.drop "static ".length).splitOn "\nstatic ").map fun p => "static " ++ p.trimRight
  let proto := here.takeWhile (·.endsWith ";")
  let bodies := here.drop proto.length
  guard (proto.length == bodies.length)
  let functions ← workers proto bodies false
  let [root] := functions.filter (fun w => known w.name && w.name.endsWith "_entry") | none
  let optimized ← if bodies.any Preprocessor.Projection.relevant then
    (workers proto bodies true).map some else some none
  return ⟨root.name,functions,optimized⟩

def kernels (definitions : List String) : List Kernel :=
  definitions.filterMap bundle

end Parser

end Vive.C.Views.Search
