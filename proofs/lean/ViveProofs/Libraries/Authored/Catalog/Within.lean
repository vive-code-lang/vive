-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import ViveProofs.Libraries.WordCopy.Worker
import Vive.Core.Reference.Library.Collection.Cloning.Within.History
import Vive.Core.Reference.Library.Collection.Cloning.Within.Reader
import Vive.Compiler.Correspondence.Equality

/-! Copies within a word owner and extension from an original vector interval. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog.Within
open Reference.Library.Collection.Cloning.Within
private def model {I : Type} (name pre success refusal frame : String) (spec : I → Reference.Library.Adapter.Call)
    (reader : (p : Checked) → (q : CheckedProc) → Option (Reference.Library.Adapter.Implementation spec p q)) :=
  rule ("Collection.Cloning.Within."++name) pre success refusal frame "constant" spec reader
private def start := "a valid vector and two word endpoints"
private def scan := "the extension role and any supplied value"
private def denied := "invalid endpoints, overflow or denied growth retain the vector"
private def alloc := "charges the capacity delta through vector_reserve after checking the original interval"
private def pure_ := "preserves memory and the original prefix"
def begin_ := model "Request.spec" start "reserves room for the entire interval and returns a bounded extension role" denied alloc Request.spec read?
def copy := model "Copy.spec" start "appends the original interval to the vector" denied alloc Copy.spec Copy.read?
def borrow_ := model "source" scan "lends the next original resident" "exhaustion preserves the role" pure_ source source?
def put_ := model "append_" scan "appends the supplied clone" "exhaustion or no capacity preserves both role and clone" pure_ append_ append?
def finish_ (early : Bool) := model "finish" scan "returns the vector with all supplied clones"
  (if early then "total" else "a pending original retains the role") pure_ (finish early) (finish? early)
structure Words extends WordCopy.Input where
  mem : Reference.Memory
  policy : RunPolicy

def Words.spec (r : Words) : Requirement :=
  ⟨r.toInput.fields r.w,r.mem,r.policy,r.toInput.post r.mem⟩

def words := relation "WordCopy.worker" "a word owner of representable size and any source, destination and count"
  "copies each original source word to the destination, including overlaps in either direction"
  "either extent outside the owner refuses before any write"
  "preserves other words, owner identity and size, arguments and memory" Words.spec
  (fun _ q => (WordCopy.inspect q).map fun g => ⟨fun r => WordCopy.worker g r.toInput⟩)

def registry : Registry
  | "word_copy_within",[] => some words
  | "vector_extend_from_within",[_] => some begin_
  | "vector_extend_copy_within",[_] => some copy
  | "vector_extend_within_source",[_] => some borrow_
  | "vector_extend_within_put",[_] => some put_
  | "vector_extend_within_finish",[_] => some (finish_ false)
  | "vector_extend_within_into_partial",[_] => some (finish_ true)
  | _,_ => none
end Catalog.Within

end ViveProofs.Libraries.Authored
