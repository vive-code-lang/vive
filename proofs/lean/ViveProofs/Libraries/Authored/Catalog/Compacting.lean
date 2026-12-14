-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Adjacent
import Vive.Core.Reference.Library.Collection.Compacting.Reader
import Vive.Core.Reference.Library.Collection.Compacting.Probe
import Vive.Core.Reference.Library.Collection.Compacting.Words
import Vive.Compiler.Correspondence.Equality

/-! Retention and fill share a scan over a selected interval.
    The pending role owns a vacancy, and a successful finish
    restores the backing with its complete live contents. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog.Compacting
open Reference.Library.Collection.Compacting
private def pure_ {I : Type} (name input result failure : String) (spec : I → Reference.Library.Adapter.Call)
    (reader : (p : Checked) → (q : CheckedProc) → Option (Reference.Library.Adapter.Implementation spec p q))
    (unit := "constant") := rule ("Collection.Compacting."++name) input result failure
      "preserves the allocation and memory, transferring residents through the declared slots" unit spec reader
private def scan := "a scan with a representable unread interval, kept prefix and unvisited suffix"
private def visit := "a pending visit with a vacancy and a replacement resident"
private def done := "the selected interval is exhausted"
private def total := "total"
private def cost := "unread resident count"
def finish_ := pure_ "finish" "an open compaction cursor" "returns the kept prefix and unread suffix in order"
  total finish read? cost
def open_ (whole clone : Bool) := pure_ "Start.spec" "a buffer of arbitrary residents and representable length"
  (if whole then "selects the entire buffer" else "opens exactly the requested interval, saving the prefix and suffix")
  (if whole then total else "reversed or out-of-range endpoints retain the buffer and any seed")
  (Reader.begin_ whole clone) (Reader.begin? whole clone)
def probe := pure_ "Task.probe" scan "borrows the first selected resident" done Task.probe Reader.probe?
def measure := pure_ "Plan.remaining" scan "returns the number of selected residents" total Plan.remaining.spec Plan.remaining.certify?
def seed := pure_ "Plan.peekSeed" "a seeded visit" "borrows its original seed" total Plan.peekSeed.spec Plan.peekSeed.certify?
def next (clone : Bool) := pure_ "Task.visit" scan "yields the first selected resident and holds its vacancy"
  (if clone then "one or fewer selected residents remain" else done) (Reader.visit clone) (Reader.visit? clone)
def put (clone : Bool) := pure_ "Task.put" visit "moves the replacement to the kept prefix" "no vacancy retains the visit and resident"
  (Reader.put clone) (Reader.put? clone)
def refill := pure_ "Reader.refill" visit "moves the replacement to the kept prefix" total Reader.refill Reader.refill?
def discard_ := pure_ "Task.skip" "an open visit" "keeps the vacancy in the scan" total Task.skip Reader.skip?
def keep := pure_ "Task.keep" scan "keeps the first selected resident and advances the cursor" done Task.keep Reader.keep?
def remove := pure_ "Task.remove" scan "returns the first selected resident and advances without keeping it" done Task.remove Reader.remove?
def replace := pure_ "Task.replace" scan "keeps the supplied replacement and returns the original resident" done Task.replace Reader.replace?
def close (clone : Bool) := pure_ "Task.close" scan "returns the kept prefix and all unvisited residents, with any original seed"
  total (Reader.close clone) (Reader.close? clone) cost
def last := pure_ "Task.last" scan "uses the seed in the final selected cell, returning the displaced value or the unused seed"
  "more than one selected resident remains" Task.last Reader.last? cost
def method : String → Option Rule
  | "compact_finish" => some finish_
  | "vector_extract_if" | "slice_fill_with" => some (open_ false false)
  | "vector_retain" => some (open_ true false)
  | "slice_fill" => some (open_ false true)
  | "vector_retain_probe" => some probe
  | "vector_retain_visit" | "slice_fill_visit" => some (next false)
  | "slice_fill_clone_next" => some (next true)
  | "slice_fill_remaining" => some measure
  | "slice_fill_seed" => some seed
  | "vector_retain_refill" => some refill
  | "vector_retain_omit" => some discard_
  | "vector_retain_keep" => some keep
  | "vector_retain_remove" => some remove
  | "slice_fill_put" => some (put false)
  | "slice_fill_clone_put" => some (put true)
  | "slice_fill_replace" => some replace
  | "vector_retain_finish" | "slice_fill_finish" => some (close false)
  | "slice_fill_cancel" => some (close true)
  | "slice_fill_last" => some last
  | _ => none
def words := pure_ "Words.Fill.spec" "a buffer of representable length, two endpoints and a word"
  "fills the half-open interval with the supplied word" "invalid endpoints preserve the complete input"
  Words.Fill.spec Words.read? "selected interval length"
def registry : Registry
  | "slice_fill_words",[] => some words
  | n,[_] => method n <|> Adjacent.method n
  | _,_ => none
end Catalog.Compacting

end ViveProofs.Libraries.Authored
