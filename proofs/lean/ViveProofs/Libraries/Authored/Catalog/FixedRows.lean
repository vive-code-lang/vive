-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import Vive.Core.Reference.Library.Collection.Fixed.Session
import Vive.Core.Reference.Library.Collection.Fixed.Push.Worker
import Vive.Compiler.Correspondence.Equality

/-! Width witnesses, fixed arrays and row vectors over arbitrary
    resident values. Each row has the width encoded by its witness. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog.FixedRows
open Reference.Library.Collection.Fixed
private def any := "any policy and memory"
private def marker := "a borrowed width witness"
private def same := "retains the input and memory"
private def table := "a table whose resident count equals its row count times its width"
private def pure_ {I : Type} (name domain result : String) (spec : I → Reference.Library.Adapter.Call)
    (check : (p : Checked) → (q : CheckedProc) → Option (Reference.Library.Adapter.Implementation spec p q)) :=
  rule ("Collection.Fixed."++name) domain result "total" same "constant" spec check
def base (one : Bool) := pure_ "Width.start" any (if one then "returns a unit width" else "returns a zero width")
  (Width.start one) (Reader.start? one)
def build (odd : Bool) := rule "Collection.Fixed.Width.build" marker
  (if odd then "twice the original width plus one" else "twice the original width")
  "refuses zero or a doubled width outside the word range" same "constant" (Width.build odd) (Reader.build? odd)
def size := pure_ "Width.read" marker "returns the witnessed width" Width.read Reader.read?
def wrapped := rule "Collection.Fixed.arrange" "a width witness and a valid buffer of arbitrary values"
  "wraps the buffer as a fixed array at exactly the witnessed length" "another length retains the original buffer"
  "transfers ownership on success and retains the witness and memory" "constant" arrange Reader.arrange?
def vector := rule "Collection.Fixed.unwrap" "an owned fixed array" "returns the original vector" "total"
  "consumes the array and preserves its allocation" "constant" unwrap Reader.unwrap?
def start := rule "Collection.Fixed.Start.spec" "an owned width witness and initial row capacity"
  "reserves width times capacity cells for an empty table"
  "a product outside the word range or allocation refusal retains the witness"
  "consumes the witness on success and charges for the backing" "constant" Start.spec Start.read?
def width := pure_ "stride" table "borrows the table’s width witness" stride Reader.width?
def length := pure_ "count" table "returns the row count" count Reader.count?
def capacity := pure_ "capacity" table "cell capacity divided by width, or the maximum word for zero width"
  Reference.Library.Collection.Fixed.capacity Reader.capacity?
def atIndex := rule "Collection.Fixed.row" table "returns the indexed row’s shared slice"
  "refuses an index beyond the initialized rows" same "constant" row Reader.row?
def transfer := rule "Collection.Fixed.flatten" table "returns the flat row-major vector" "total"
  "consumes the table and preserves all residents and their allocation" "constant" flatten Reader.flatten?
def push := rule "Collection.Fixed.Push.spec" (table++" and a valid fixed array of the same width")
  "appends the row and increments the count, including for zero width"
  "refuses a full row counter, unrepresentable capacity or denied allocation"
  "retires the donor allocation on success. Refusal retains both inputs and the held count"
  "row width" Push.spec Push.read?
def registry : Registry
  | "width_zero",[] => some (base false)
  | "width_one",[] => some (base true)
  | "width_even",[_] => some (build false)
  | "width_odd",[_] => some (build true)
  | "fixed_width",[_] => some size
  | "fixed_array",[_,_] => some wrapped
  | "fixed_array_into_vector",[_,_] => some vector
  | "row_vector_width",[_,_] => some width
  | "row_vector_row",[_,_] => some atIndex
  | "row_vector_capacity",[_,_] => some capacity
  | "row_vector_push",[_,_] => some push
  | "vector_into_flattened",[_,_] => some transfer
  | _,_ => none
end Catalog.FixedRows

end ViveProofs.Libraries.Authored
