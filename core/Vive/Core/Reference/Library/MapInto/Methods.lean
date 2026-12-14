-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapInto.Forward
import Vive.Core.Reference.Library.MapInto.Close
import Vive.Core.Reference.Library.MapInto.Clear
import Vive.Core.Reference.Library.Adapter.Lending

namespace Vive.Core.Reference.Library.MapInto.Methods
open Adapter.Raw
variable [DecidableEq Instr]

private def row := "A sparse row of hash/key/value buckets with correct resident count and fewer than 2^64 buckets"
private def it := row ++ ". Every bucket before the cursor is vacant and the cursor is at most the capacity"

private def ruleFor (kind : Query) (roles : List Vive.Core.Slot := []) : Contract :=
  let unchanged := "Retains the entire row and memory"
  let exhausted := "On exhaustion returns the original cursor and no item"
  let nonempty := "If a pair remains, retains the original cursor and memory"
  let always := "Always succeeds"
  let (input,success,refusal,frame) := match kind with
    | .mapLen => (row,"Returns the exact resident count",always,unchanged)
    | .capacity => (row,"Returns the bucket count n minus floor(n / 4)",always,unchanged)
    | .isEmpty => (row,"Returns one if the table has no residents and zero otherwise",always,unchanged)
    | .releaseMap => (row,"Releases the empty backing","Refuses if a pair remains",
        "On refusal preserves the map and memory. Success removes the allocated width from held memory")
    | .dropMap => (row,"Consumes the map",always,"Releases its backing and all residents in reverse storage order")
    | .start | .wrap => (row,"Takes the map and opens its cursor at bucket zero",always,unchanged)
    | .len | .wrappedLen => (it,"Returns the exact remaining count",always,unchanged)
    | .next | .wrappedNext => (it,"Transfers both fields of the first remaining bucket and advances past it",
        exhausted,"Clears the delivered bucket and preserves every other bucket and memory")
    | .key | .value =>
      let field := if kind = .key then "key" else "value"
      (it,"Transfers the " ++ field ++ " of the first remaining bucket and advances past it",
        exhausted,"Clears the delivered bucket, releases its other field and preserves every other bucket")
    | .empty | .wrappedEmpty =>
      (it,"Releases the empty backing",nonempty,"Consumes the empty cursor and removes its capacity from held memory")
    | .finish => (it,"Takes the drain and returns an empty map with mask capacity minus one",nonempty,unchanged)
    | .pairs => (it,"Opens the projection and returns its pair iterator at the same position",always,unchanged)
  observe (loans? roles 2 [0]) ⟨"Vive.Core.Reference.Library.MapInto.spec",input,success,refusal,frame,"constant"⟩
    (spec kind) (fun p => (paths kind p).family)

private def close (kind : Close.Mode) : Contract :=
  let frame := if kind=.recover then "Returns an empty map of the original capacity"
    else "Releases the empty backing after the last pair"
  rule "Vive.Core.Reference.Library.MapInto.Close.Mode.spec" it
    "Releases each unread key and then its value in ascending bucket order" "Always succeeds"
    frame "unread pairs" kind.spec (Close.certify? kind)

private def take (t : Forward.Take) (k v : Ty) : Contract :=
  let base := ruleFor t.query
  let key := k == .word && t != .value
  let value := v == .word && t != .key
  if key || value then
    let meaning := {base.meaning with
      model := "Vive.Core.Reference.Library.MapInto.Forward.spec"
      input := it ++ ". The next resident has the declared word fields"}
    ⟨meaning,Forward.Request key value,Forward.spec t,Forward.certify? t key value⟩
  else base

def get (roles : List Vive.Core.Slot) : Registry
  | "map_clear",[_,_] => some (rule "Vive.Core.Reference.Library.MapInto.Clear.spec" row
      "Releases each occupied bucket in ascending index order, value before key" "Always succeeds"
      "Returns an empty row with the same width and mask" "live pairs" Clear.spec Clear.certify?)
  | "map_len",[_,_] => some (ruleFor .mapLen roles)
  | "map_capacity",[_,_] => some (ruleFor .capacity roles)
  | "map_is_empty",[_,_] => some (ruleFor .isEmpty roles)
  | "map_release_empty",[_,_] => some (ruleFor .releaseMap)
  | "map_drop",[_,_] => some (ruleFor .dropMap)
  | "map_into_iter",[_,_] => some (ruleFor .start)
  | "map_into_keys",[_,_] | "map_into_values",[_,_] | "map_drain",[_,_] => some (ruleFor .wrap)
  | "map_into_len",[_,_] => some (ruleFor .len roles)
  | "map_drain_len",[_,_] | "map_into_projection_len",[_,_,_] => some (ruleFor .wrappedLen roles)
  | "map_into_next",[k,v] => some (take .into k v)
  | "map_drain_next",[k,v] => some (take .drain k v)
  | "map_into_keys_next",[k,v] => some (take .key k v)
  | "map_into_values_next",[k,v] => some (take .value k v)
  | "map_into_projection_pairs",[_,_,_] => some (ruleFor .pairs)
  | "map_into_release_empty",[_,_] => some (ruleFor .empty)
  | "map_into_projection_release_empty",[_,_,_] => some (ruleFor .wrappedEmpty)
  | "map_drain_finish_empty",[_,_] => some (ruleFor .finish)
  | "map_drain_close",[_,_] => some (close .recover)
  | "map_into_discard",[_,_] => some (close .discardIter)
  | "map_drain_discard",[_,_] => some
      ⟨{(close .discardIter).meaning with model:="Vive.Core.Reference.Library.MapInto.Close.discardDrain"},
        Cursor,Close.discardDrain,Close.discard?⟩
  | _,_ => none

end Vive.Core.Reference.Library.MapInto.Methods
