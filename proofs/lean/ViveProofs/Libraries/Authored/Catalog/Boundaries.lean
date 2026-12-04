-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Collection
import Vive.Core.Reference.Library.Collection.Boundary.Start
import Vive.Core.Reference.Library.Collection.Boundary.Probe
import Vive.Core.Reference.Library.Collection.Boundary.Answer

/-! Caller decisions partition a slice by adjacent residents or
    inclusive separators, with a distinct pending probe role. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog.Boundaries
open Reference.Library.Collection.Boundary
def name : Mode → String | .adjacent => "slice_chunk_by" | .inclusive => "slice_split_inclusive"
def startName (m : Mode) (back : Bool) := name m ++ if back then "_next_back" else "_next"
private def inputs := "a representable slice of arbitrary residents and its corresponding partition role"
private def frame := "retains backing and memory, exchanges the role on success and restores it on refusal"
private def always := "total"
private def make c n result refusal := Windows.make c ("Boundary.Plan."++n) inputs result refusal frame
def init := make Plan.open_ "open_" "opens the entire slice" always
def measure := make Plan.hint "hint" "the number of parts is at most the remaining length, and at least one if nonempty" always
def start_ (m : Mode) (back : Bool) := make (Plan.begin_ m back) "begin_"
  (if back then "starts scanning the final part" else "starts scanning the first part") "empty remaining interval"
def probe (m : Mode) := make (Plan.ask_ m) "ask_"
  (if m=.adjacent then "borrows the two neighbors across the next boundary in their source order"
   else "borrows the next possible delimiter, skipping the final element when scanning backward")
  "the scan has stopped or reached the opposing end"
def next (m : Mode) := make (Plan.response m) "response"
  (if m=.adjacent then "groups neighbors on any nonzero word, and stops on zero"
   else "includes a nonzero delimiter in the preceding part, and advances on zero") always
def publish (m : Mode) := make (Plan.finish_ m) "finish_"
  "returns the selected nonempty shared interval and a token for the remainder" "a decision remains pending"
def method (m : Mode) (n : String) : Option Rule :=
  let id := name m
  if n=id then some init
  else if n=id++"_size_hint" then some measure
  else if n=startName m false then some (start_ m false)
  else if n=startName m true then some (start_ m true)
  else if n=id++"_probe" then some (probe m)
  else if n=id++"_answer" then some (next m)
  else if n=id++"_finish" then some (publish m)
  else none
def registry : Registry
  | n,[_] => method .adjacent n <|> method .inclusive n
  | _,_ => none
end Catalog.Boundaries

end ViveProofs.Libraries.Authored
