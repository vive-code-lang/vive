-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Collection
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.Collection.Laws.Chunks.Execution
import Vive.Core.Reference.Library.Collection.Laws.Take
import Vive.Core.Reference.Library.Collection.Laws.Sliding

/-! Shared fixed-width rows, overlapping windows, chunk iterators
    and ownership of their mutable counterparts. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog
open Reference Reference.Library Adapter
namespace Partitions
open Reference.Library.Collection
private def shape := "A window or buffer of representable length, with arbitrary resident values"
private def cursor := "A valid iterator over the supplied collection"
private def zero := "Refuses a zero width"
private def bad := "Refuses out-of-range or reversed endpoints"
private def always := "Always succeeds"
private def empty := "Refuses an exhausted iterator"
private def same := "Retains all inputs and memory"
private def acquire := "Transfers the allocation on success, preserving the other inputs and memory"
private def close := "Returns the underlying allocation, consumes the cursor and preserves memory"
private def step := "Returns the exact remaining interval. Retains the backing array and memory"
private def initial (c : Reference.Library.Collection.Contract) (n res : String) (err := zero) (own := false) :=
  Windows.make c n shape res err (if own then acquire else same)
private def observed (c : Reference.Library.Collection.Contract) (n res : String) (err := always) (frame := same) :=
  Windows.make c n cursor res err frame
private def end_ (reverse : Bool) := if reverse then "last" else "first"
def chunks (reverse exact_ owned : Bool) :=
  let rem := if exact_ then "The short remainder is outside the iteration" else "The last chunk can be short"
  let start := if reverse then "end" else "beginning"
  let result := "Partitions from the "++start++" by the supplied width. "++rem
  let contract := if owned then Chunks.owned reverse exact_ else Chunks.shared reverse exact_
  initial contract (if owned then "Chunks.owned" else "Chunks.shared") result zero owned
def next (reverse exact_ : Bool) := observed (Chunks.next reverse exact_) "Chunks.next"
  ("Returns the "++end_ reverse++" remaining chunk in the iterator’s direction") empty step
def count (exact_ : Bool) := observed (Chunks.lengthMut exact_) "Chunks.lengthMut" "Returns the number of remaining chunks"
def exit (exact_ : Bool) := observed (Chunks.close exact_) "Chunks.close" "Recovers the buffer" always close
def slide (back : Bool) := observed (Sliding.step back) "Sliding.step"
  ("Returns the window at the "++end_ back++" remaining start position") empty step
def tagged (tag : UInt64) (what : String) := Windows.make (Take.range tag) "Take.range" "An endpoint word" what always same

def method : String → Option Rule
  | "slice_as_chunks" => some (initial (Rows.create false) "Rows.create" "Returns complete equal-width rows, then the trailing remainder")
  | "slice_as_rchunks" => some (initial (Rows.create true) "Rows.create" "Returns the leading remainder, then complete equal-width rows")
  | "slice_chunk_rows_len" => some (observed Rows.length_ "Rows.length_" "Returns the number of complete rows")
  | "slice_chunk_row" => some (observed Rows.get "Rows.get" "Returns the indexed shared row" "Refuses an out-of-range row index")
  | "slice_windows" => some (initial Sliding.create "Sliding.create" "Creates an iterator over every in-range start of an overlapping window")
  | "slice_windows_len" => some (observed Sliding.size "Sliding.size" "Returns the count of unread window positions")
  | "slice_windows_next" => some (slide false)
  | "slice_windows_next_back" => some (slide true)
  | "slice_take_mut_range" => some (initial Take.create "Take.create" "Returns the owning cursor with the requested bounds" bad true)
  | "slice_take_mut" => some (initial Take.whole "Take.whole" "Returns the owning cursor with the full bounds" always true)
  | "slice_take_mut_len" => some (observed Take.size "Take.size" "Returns the remaining interval length")
  | "slice_take_mut_close" => some (observed Take.close "Take.close" "Returns the buffer and both remaining endpoints" always close)
  | "slice_chunks" => some (chunks false false false)
  | "slice_rchunks" => some (chunks true false false)
  | "slice_chunks_exact" => some (chunks false true false)
  | "slice_rchunks_exact" => some (chunks true true false)
  | "slice_chunks_len" | "slice_chunks_exact_len" => some (observed Chunks.left "Chunks.left" "Returns the number of remaining chunks")
  | "slice_chunks_next" => some (next false false)
  | "slice_chunks_next_back" => some (next true false)
  | "slice_chunks_exact_next" => some (next false true)
  | "slice_chunks_exact_next_back" => some (next true true)
  | "slice_chunks_exact_remainder" => some (observed Chunks.remainder "Chunks.remainder" "Returns the fixed excluded remainder")
  | "slice_chunks_mut" => some (chunks false false true)
  | "slice_rchunks_mut" => some (chunks true false true)
  | "slice_chunks_exact_mut" => some (chunks false true true)
  | "slice_rchunks_exact_mut" => some (chunks true true true)
  | "slice_chunks_mut_len" => some (count false)
  | "slice_chunks_exact_mut_len" => some (count true)
  | "slice_chunks_mut_close" => some (exit false)
  | "slice_chunks_exact_mut_close" => some (exit true)
  | _ => none
def registry : Registry
  | "chunk_row_count",[] => some (Windows.make Rows.shapeLen "Rows.shapeLen" "A row layout" "Returns the row count" always same)
  | "slice_range_to",[] => some (tagged 0 "Encodes an exclusive prefix endpoint")
  | "slice_range_to_inclusive",[] => some (tagged 1 "Encodes an inclusive prefix endpoint")
  | "slice_range_from",[] => some (tagged 2 "Encodes a suffix endpoint")
  | n,[_] => method n
  | _,_ => none
end Partitions
end Catalog

end ViveProofs.Libraries.Authored
