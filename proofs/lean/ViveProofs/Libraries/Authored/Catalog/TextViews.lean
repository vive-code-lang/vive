-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Collection
import Vive.Core.Reference.Library.UTF8.Views.Roles
import Vive.Core.Reference.Library.UTF8.Views.Borrow
import Vive.Compiler.Correspondence.Equality

/-! Byte-vector access, validated text ranges, and caller-held
    string and iterator roles from the authored libraries. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog.TextViews
open Reference.Library.UTF8.Views
private def domain := "representable storage for the given bytes and the corresponding cursor or range"
private def frame := "preserves the source and memory and retains the input role on refusal"
private def bad := "a range endpoint is out of bounds or inside a scalar, or endpoints are reversed"
private def outside := "out-of-bounds byte range"
private def always := "total"
private def make (c : Reference.Library.Collection.Contract) (n result : String) (err := always) (effects := frame) :=
  rule ("UTF8.Views.Plan."++n) domain result err effects "constant" c.spec c.certify?
def create := rule "UTF8.Views.Borrow.spec" "a backed byte view, or an empty descriptor, with representable length"
  "returns a shared view of the entire valid UTF-8 sequence"
  "returns the longest valid prefix and the malformed width, or zero for truncation"
  "preserves the original byte view and memory" "byte length" Borrow.spec Borrow.read?
def asView := make Plan.asView "asView" "opens the complete string"
def read (f : Form) := make (Plan.read f) "read" "returns the indexed byte" outside
def slice (f : Form) := make (Plan.slice f) "slice" "returns a shared slice with the requested start and width" outside
def readView (f : Form) := make (Plan.readView f) "readView" "returns the indexed byte relative to the view" outside
def count (f : Form) := make (Plan.count f) "count" "returns the number of bytes in the view"
def empty (f : Form) := make (Plan.empty f) "empty" "returns one iff the byte length is zero"
private def edge := "returns one exactly at scalar boundaries through the end of the text"
def check := make (Plan.check .string) "check" edge
def checkView (f : Form) := make (Plan.checkView f) "checkView" edge
def split (f : Form) := make (Plan.split f) "split" "returns the prefix and suffix at a boundary in the view" bad
def sub (f : Form) := make (Plan.sub f) "sub" "returns the indicated substring of the view" bad
def advance (back : Bool) := make (Plan.bytesNext back) "bytesNext"
  (if back then "takes the final byte and shortens the upper bound" else "takes the first byte and advances the lower bound")
  "empty iterator"
def acquire := make Plan.acquire "acquire" "opens the entire string exclusively" always "transfers the string into the role"
def limited := make Plan.limited "limited" "opens an exclusive substring" bad
  "transfers the string into the role on success and retains it on refusal"
def release := make Plan.release "release" "returns the enclosed string" always "consumes the role and preserves its string"
def familyName (f : Form) := if f=.borrowed then "utf8_borrow_" else "utf8_str_"
def shared (f : Form) : String → Option Rule
  | "is_char_boundary" => some (checkView f)
  | "len" => some (count f)
  | "is_empty" => some (empty f)
  | "byte" => some (readView f)
  | "get" => some (sub f)
  | "split_at_checked" => some (split f)
  | _ => none
def encoder := make Plan.encode16 "encode16" "opens a UTF-16 encoder with no pending surrogate"
def clone := make Plan.clone16 "clone16" "copies the unread bounds and pending surrogate"
def characters := make Plan.chars "chars" "opens the character iterator at the view’s original base and endpoints"
def method : String → Option Rule
  | "utf8_from_bytes" => some create
  | "utf8_as_str" => some asView
  | "utf8_string_is_char_boundary" => some check
  | "utf8_string_byte" => some (read .string)
  | "byte_vector_get" => some (read .vector)
  | "byte_vector_slice" => some (slice .vector)
  | "utf8_string_bytes_range" => some (slice .string)
  | "utf8_string_as_bytes" => some (make Plan.data "data" "returns a shared slice of every byte")
  | "utf8_str_as_bytes" => some (make Plan.viewData "viewData" "borrows the precise view interval" outside)
  | "utf8_str_take_range" => some (make (Plan.remove false) "remove" "takes a checked substring and advances past it from the selected end" bad)
  | "utf8_str_take_split" => some (make (Plan.remove true) "remove" "takes the segment before or after a checked separator, optionally including it in the prefix" bad)
  | "utf8_string_into_bytes" => some (make Plan.unbox "unbox" "returns the original byte vector" always "consumes the string and transfers its allocation")
  | "utf8_string_get_mut" => some limited
  | "utf8_string_as_mut_str" => some acquire
  | "utf8_mut_str_finish" => some release
  | "utf8_bytes_next" => some (advance false)
  | "utf8_bytes_next_back" => some (advance true)
  | "utf8_str_chars" => some characters
  | "utf8_str_bytes" | "utf8_str_lines" | "utf8_str_lines_any" | "utf8_lines_clone"
  | "utf8_str_split_whitespace" | "utf8_whitespace_clone" => some (make Plan.pair "pair" "returns an iterator with the same unread interval")
  | "utf8_str_encode_utf16" => some encoder
  | "utf16_encode_clone" => some clone
  | "utf8_str_split_ascii_whitespace" => some (make Plan.words "words" "opens an ASCII whitespace iterator with empty caches")
  | n => if n.startsWith (familyName .borrowed) then shared .borrowed (n.drop 12)
    else if n.startsWith (familyName .string) then shared .string (n.drop 9)
    else none
def registry : Registry
  | n,[] => method n
  | _,_ => none
end Catalog.TextViews

end ViveProofs.Libraries.Authored
