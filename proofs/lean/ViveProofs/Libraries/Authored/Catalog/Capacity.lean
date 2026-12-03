-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Collection
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.Collection.Capacity.Laws

/-! Capacity changes for arbitrary resident values, including text
    with aligned physical backing and exact logical capacity. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog
open Reference Reference.Library Adapter
namespace Capacity
open Reference.Library.Collection
open Reference.Library.Collection.Capacity (Style Mode)
def request (s : Style) (m : Mode) (pre : s.packed → m≠.box) (res : String) :=
  Windows.mathematical (Collection.Capacity.resize s m) "Capacity.spec"
    (if s.packed then "Initialized contents within the signed-size logical capacity, backed by that capacity rounded up to eight bytes"
     else "Arbitrary initialized contents within the representable buffer capacity")
    res "Refuses an unrepresentable capacity or a denied allocation before publishing changes"
    "Preserves every item and its position. A growing backing is charged for the extension. Shrinking obtains the new backing before releasing the old one"
    Collection.Capacity.Request.input (Collection.Capacity.spec s m) (Collection.Capacity.exact s m pre)
def reserve (s : Style) (exact_ : Bool) := request s (.reserve exact_) (by intro _; simp)
  (if exact_ then "Grows to the maximum of current capacity and length plus additional"
   else "Ensures room for the additional items using geometric growth")
def shrink (s : Style) (fit : Bool) := request s (.shrink fit) (by intro _; simp)
  (if fit then "Trims logical capacity to the live length"
   else "Trims logical capacity, flooring it at the length and requested minimum")
def box := request .vector .box (by intro h; contradiction)
  "Moves the contents into a boxed slice with capacity equal to length"
def recover := Windows.make (Handle.recover (Handle.bare Collection.Capacity.cells)) "Handle.recover" "An owned boxed slice"
  "Transfers the underlying buffer to a vector" "Always succeeds" "Consumes the boxed slice and retains its allocation and contents"
def borrowed := Windows.make Collection.Capacity.boxedView "Capacity.boxedView" "A shared boxed slice with representable length"
  "Borrows the entire initialized sequence" "Always succeeds on a valid slice" "Preserves the sliced allocation and memory"

def method (s : Style) : String → Option Rule
  | "reserve" => some (reserve s false)
  | "reserve_exact" => some (reserve s true)
  | "shrink_to" => some (shrink s false)
  | "shrink_to_fit" => some (shrink s true)
  | _ => none
def registry : Registry
  | "vector_into_boxed_slice",[_] => some box
  | "boxed_slice_into_vec",[_] => some recover
  | "boxed_slice_view",[_] => some borrowed
  | name,[_] =>
    if name.startsWith "heap_" then method .heap (name.drop 5)
    else if name.startsWith "vector_" then method .vector (name.drop 7)
    else none
  | name,[] =>
    if name.startsWith "byte_vector_" then method .bytes (name.drop 12)
    else if name.startsWith "utf8_string_" then method .text (name.drop 12)
    else none
  | _,_ => none
end Capacity
end Catalog

end ViveProofs.Libraries.Authored
