-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.ModuleGraph

namespace Vive.Surface.ModuleGraph

/-- The Core source that implements a bundled value module. -/
def providerFile? : String → Option String
  | "std.bytes" => some "byte_order.vive"
  | "std.utf8" => some "utf8.vive"
  | "std.search" => some "search.vive"
  | "std.vector" => some "vector_transfer.vive"
  | "std.deque" => some "deque_into_iter.vive"
  | "std.hashmap" => some "owned_hash_map.vive"
  | "std.hashset" => some "owned_hash_set.vive"
  | _ => none

/-- Only a value module supplied by the installation selects a provider.
    Project files and overlays can use the same module name independently. -/
def Libraries.providers (lib : Libraries) (graph : ModuleGraph) : List System.FilePath :=
  graph.modules.toList.filterMap fun unit => do
    let name := unit.parsed.name.text
    let provider ← providerFile? name
    let path := lib.surface / (name.replace "." "/" ++ ".vive")
    guard (unit.path == path.toString)
    return lib.core / "std" / provider

end Vive.Surface.ModuleGraph
