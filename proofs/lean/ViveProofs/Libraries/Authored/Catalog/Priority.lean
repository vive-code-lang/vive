-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Priority.Core
import ViveProofs.Libraries.Authored.Catalog.Priority.Vector
import ViveProofs.Libraries.Authored.Catalog.Priority.Retain
import ViveProofs.Libraries.Authored.Catalog.Priority.Drain
import ViveProofs.Libraries.Authored.Catalog.Priority.Edit
import ViveProofs.Libraries.Authored.Catalog.Priority.Append

namespace ViveProofs.Libraries.Authored.Catalog.Priority

open Vive.Core

def registry (rs : List Record) : Registry
  | "heap_push",[k] => some (push rs k)
  | "heap_pop",[k] => some (pop rs k false)
  | "heap_peek_mut_pop",[k] => some (pop rs k true)
  | "heap_peek_mut",[_] => some peek
  | "heap_peek_mut_release",[_] => some release
  | "#`zero_10_BinaryHeap",[_] => some zero
  | "heap_clear",[_] => some (clear true)
  | "vector_clear",[_] => some (clear false)
  | "heap_from_vector",[k] => some (adopt rs k)
  | "heap_into_sorted_vector",[k] => some (intoSorted rs k)
  | "vector_heap_sort_range",[k] => some (sortRange rs k)
  | "heap_retain",[_] => some Walk.start
  | "heap_retain_keep",[_] => some Walk.keep
  | "heap_retain_remove",[_] => some Walk.remove
  | "heap_retain_discard",[_] => some Walk.discard
  | "heap_retain_close",[k] => some (Walk.close rs k)
  | "heap_drain",[_] => some Draining.start
  | "heap_drain_next",[_] => some (Draining.next false)
  | "heap_drain_next_back",[_] => some (Draining.next true)
  | "heap_drain_finish_empty",[_] => some Draining.finish
  | "heap_drain_close",[_] => some Draining.close
  | "heap_peek_mut_edit",[_] => some Editing.enter
  | "heap_edit_close",[k] => some (Editing.close rs k)
  | "heap_edit_pop",[k] => some (Editing.pop rs k)
  | "heap_append",[k] => some (Joining.append rs k)
  | _,_ => none

end ViveProofs.Libraries.Authored.Catalog.Priority
