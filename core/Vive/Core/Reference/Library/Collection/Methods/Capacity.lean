-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Methods.Windows
import Vive.Core.Reference.Library.Collection.Capacity.Laws

/-! Capacity changes for arbitrary resident values, including text
    with aligned physical backing and exact logical capacity. -/
namespace Vive.Core.Reference.Library.Collection.Methods.Capacity
open Adapter Adapter.Raw
open Reference.Library.Collection.Capacity (Style Mode)
variable [DecidableEq Instr]

private def effect (s : Style) : Mode → String
  | .reserve true => "Grows to the maximum of current capacity and length plus additional"
  | .reserve false =>
    if s.packed then "When growth is needed, takes the largest of 8, twice the capacity and length plus additional"
    else "When growth is needed, takes the larger of length plus additional and double capacity (4 from zero). If doubling overflows, uses length plus additional"
  | .shrink true => "Trims logical capacity to the live length"
  | .shrink false => "Trims logical capacity, flooring it at the length and requested minimum"
  | .box => "Moves the contents into a boxed slice with capacity equal to length"

def request (s : Style) (m : Mode) (pre : s.packed → m≠.box) :=
  Windows.mathematical (Collection.Capacity.resize s m) "Capacity.spec"
    (if s.packed then "Initialized contents within the signed-size logical capacity, backed by that capacity rounded up to eight bytes"
     else "Arbitrary initialized contents within the representable buffer capacity")
    (effect s m) "Refuses unrepresentable capacity before allocation. Denied allocation preserves the receiver and held capacity"
    "Preserves every item, its position and any scalar argument. Growth charges the extension. A smaller backing is obtained before releasing the old one"
    Collection.Capacity.Request.input (Collection.Capacity.spec s m) (Collection.Capacity.exact s m pre)
def reserve (s : Style) (exact_ : Bool) := request s (.reserve exact_) (by intro _; simp)
def shrink (s : Style) (fit : Bool) := request s (.shrink fit) (by intro _; simp)
def vector (m : Mode) := request .vector m (by intro h; contradiction)
def box := vector .box
def recover := Windows.make (Handle.recover (Handle.bare Collection.Capacity.cells)) "Handle.recover" "An owned boxed slice"
  "Transfers the underlying buffer to a vector" "Always succeeds" "Consumes the boxed slice and retains its allocation and contents"
def borrowed := Windows.make Collection.Capacity.boxedView "Capacity.boxedView" "A shared boxed slice"
  "Borrows the entire initialized sequence" "Always succeeds on a valid slice" "Preserves the sliced allocation and memory"

def method (s : Style) : String → Option Adapter.Raw.Contract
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
end Vive.Core.Reference.Library.Collection.Methods.Capacity
