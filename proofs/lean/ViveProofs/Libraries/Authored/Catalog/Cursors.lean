-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import Vive.Core.Reference.Library.ByteCursor.Operations
import Vive.Core.Reference.Library.ByteCursor.History

/-! An interval over an anchored byte source. Its units and its
    original endpoints determine the public checks. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog.Cursors
open Reference.Library.ByteCursor
private def view := "byte view of representable length and word endpoints"
private def frame := "retains the input descriptor and memory"
private def units := "constant"
def create (bit : Bool) := rule "ByteCursor.State.valid" view
  (if bit then "opens the requested bit interval" else "opens the requested byte interval")
  "refuses an unrepresentable source extent, reversed endpoints or a stop beyond the extent" frame units
  (initial bit) (Reader.open? bit)
def duplicate := rule "ByteCursor.fork" view "copies the entire interval to a trial" "total" frame units fork Reader.copy?
def publish := rule "ByteCursor.commit" (view++" and a trial")
  "consumes the trial and adopts its interval when both endpoints narrow the cursor"
  "a widening trial leaves both cursors intact" frame units commit Reader.commit?
def distance := rule "ByteCursor.count" view "returns the remaining length of a valid interval" "total" frame units count Reader.measure?
def advance (back : Bool) := rule "ByteCursor.consume" view
  ("consumes the supplied width from the " ++ (if back then "back" else "front"))
  "refuses a width greater than the remaining count" frame units (consume back) (Reader.consume? back)
def byte (back move : Bool) := rule "ByteCursor.bytes" view
  ("takes the requested "++ (if back then "suffix" else "prefix") ++
    if move then " and advances the range" else " and preserves the range")
  "refuses a width exceeding the range or physical view, retaining the cursor" frame units (bytes back move) (Reader.read? back move)

def name (back move : Bool) := (if move then "byte_cursor_read" else "byte_cursor_peek") ++ (if back then "_back" else "")
def registry : Registry
  | "byte_cursor_open",[] => some (create false)
  | "bit_cursor_open_be",[] | "bit_cursor_open_le",[] => some (create true)
  | "cursor_fork",[_] => some duplicate
  | "cursor_commit",[_] => some publish
  | "cursor_consume",[_] => some (advance false)
  | "cursor_consume_back",[_] => some (advance true)
  | "byte_cursor_peek",[] => some (byte false false)
  | "byte_cursor_read",[] => some (byte false true)
  | "byte_cursor_peek_back",[] => some (byte true false)
  | "byte_cursor_read_back",[] => some (byte true true)
  | _,_ => none
end Catalog.Cursors

end ViveProofs.Libraries.Authored
