-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.ModuleGraph

namespace Vive.Surface.ModuleGraph

private def providerName? : String → Option String
  | "std.bytes" => some "byte_order"
  | "std.utf8" => some "utf8"
  | "std.search" => some "search"
  | "std.vector" => some "vector_transfer"
  | "std.deque" => some "deque_into_iter"
  | "std.hashmap" => some "owned_hash_map"
  | "std.hashset" => some "owned_hash_set"
  | _ => none

/-- Only a value module supplied by the installation selects a provider.
    Project files and overlays can use the same module name independently. -/
def Libraries.providers (lib : Libraries) (graph : ModuleGraph) : List System.FilePath :=
  graph.modules.toList.filterMap fun unit => do
    let name := unit.parsed.name.text
    let provider ← providerName? name
    let path := lib.surface / (name.replace "." "/" ++ ".vive")
    guard (unit.path == path.toString)
    return lib.core / "std" / (provider ++ ".vive")

end Vive.Surface.ModuleGraph
