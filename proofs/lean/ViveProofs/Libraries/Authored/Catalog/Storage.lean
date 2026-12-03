-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Collection
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.Collection.Laws.Handle

/-! Generic count, capacity, disposal and owner transfer on the
    declared records of Core collections. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog
open Reference Reference.Library Adapter
namespace Storage
open Reference.Library.Collection
open Windows (make)
private def valid := "A receiver with representable sizes and arbitrary element values"
private def noFailure := "Always succeeds"
private def readOnly := "Retains the receiver, inputs and memory"
private def length := "Returns the number of live items"
private def zero := "Returns 1 iff the collection is empty"
private def observed (c : Reference.Library.Collection.Contract) (model result : String) := make c model valid result noFailure readOnly

def count (h : Handle) (shared : Bool) := observed (h.count shared) "Handle.count" length
def empty (h : Handle) := observed h.empty "Handle.empty" zero
def capacity (h : Handle) := observed h.reserved "Handle.reserved" "Returns the usable capacity"
def finish (h : Handle) := make h.releaseEmpty "Handle.releaseEmpty" valid "Releases the allocation and auxiliary owners"
  "Refuses when any resident remains, retaining the receiver and memory" "Consumes the receiver on success with the exact release order"
def dispose (h : Handle) := make h.discard "Handle.discard" valid "Releases the whole receiver and its contents" noFailure
  "Consumes the receiver. Its recursive release determines the complete final memory"
def transfer (h : Handle) (wrap : Bool) :=
  make (if wrap then h.wrap else h.recover) (if wrap then "Handle.wrap" else "Handle.recover")
    valid (if wrap then "Encapsulates the receiver in a new owner" else "Returns the owner inside the receiver")
    noFailure "Transfers custody, preserving the contents and memory"

private def shapes : List (String × Nat × Handle × Bool) :=
  [("vector",1,.dense,true),("deque",1,.deque,true),("deque_into",1,Handle.deque.wrapped,false),
   ("heap",1,.heap,true),("list",1,.list,true),("list_into",1,Handle.list.wrapped,false),
   ("map",2,.map,true),("set",1,.set,true),("policy_map",3,.custom,true),("policy_set",2,Handle.custom.wrapped,true),
   ("btree",2,.tree,true),("btree_set",1,Handle.tree.wrapped,true),
   ("btree_into",2,.treeInto,true),("btree_set_into",1,Handle.treeInto.wrapped,true),
   ("btree_into_projection",3,Handle.treeInto.wrapped,true),
   ("map_into",2,.into,false),("set_into",1,.into,false),("map_into_projection",3,Handle.into.wrapped,true),
   ("map_drain",2,Handle.into.wrapped,true),("set_drain",1,.setDrain,true),
   ("vector_into",1,Handle.compact.wrapped,false),("vector_drain",1,Handle.compact.wrapped.wrapped,true),
   ("heap_drain",1,Handle.compact.wrapped.wrapped.wrapped,true),("vector_splice",1,.splice,true),
   ("byte_vector",0,.bytes,true),("utf8_string",0,Handle.bytes.wrapped,true)]

def lookup (name : String) (arity : Nat) : Option Rule :=
  shapes.findSome? fun (id,n,h,shared) => do
    let suffix := id++"_"
    if n != arity || !(name.startsWith suffix) then none
    match name.drop suffix.length with
    | "len" | "len_ref" | "read_len" => some (count h shared)
    | "capacity" | "capacity_ref" => some (capacity h)
    | "is_empty" => some (empty h)
    | "release_empty" => if h.source.kind=.compact then none else some (finish h)
    | "drop" => if id.endsWith "_into" || id.endsWith "_projection" then none else some (dispose h)
    | _ => none

def positional (zero : Bool) :=
  observed (Role.span zero) "Role.span" (if zero then "Returns 1 iff the endpoints coincide" else "Returns the half-open window length")
def anchored (token : Term) := observed (Role.length (object "owner") token) "Role.length" "Returns the remaining count"
def keyed (token : Term) := observed (Role.count token) "Role.count" "Returns the remaining count"
def sizes : String → Option Rule
  | "btree_iter_len" => some (anchored Role.tree)
  | "btree_projection_len" => some (anchored (tuple [Role.tree]))
  | "btree_set_iter_len" => some (observed (Role.length Handle.tree.wrapped.owner.ref (tuple [Role.tree])) "Role.length" "Returns the remaining count")
  | "btree_iter_mut_len" => some (keyed (tuple [object "tree",object "position",bits Role.last]))
  | "list_iter_len" => some (anchored Role.list)
  | "list_iter_mut_len" => some (keyed (tuple [object "list",Handle.word "front",Handle.word "back",bits Role.last]))
  | "set_iter_len" => some (anchored Role.set)
  | "map_iter_len" | "map_projection_len" => some (anchored Role.map)
  | "map_iter_mut_len" => some (keyed (tuple [tuple [object "cells",Handle.word "mask",Handle.word "pos",bits Role.last]]))
  | "cursor_len" | "utf8_borrow_len" | "utf8_str_len" => some (positional false)
  | "utf8_borrow_is_empty" | "utf8_str_is_empty" => some (positional true)
  | "word_byte_window_len" => some (observed (Role.length (object "words") (tuple [Handle.word "first",bits Role.last]))
      "Role.length" "Returns the byte count")
  | "row_vector_len" => some (observed (Role.count (tuple [object "storage",object "width",bits Role.last])) "Role.count" "Returns the row count")
  | "packed_len" => some (observed (Role.count (tuple [object "data",bits Role.last])) "Role.count" "Returns the byte length")
  | "deque_iter_mut_len" => some (observed (Role.count (tuple [object "ring",Handle.word "first",Handle.word "stop"]) Role.remaining)
      "Role.count" "Returns the remaining window length")
  | _ => none

def movement : String → Option Rule
  | "list_into_iter" => some (transfer .list true)
  | "list_into_remaining" => some (transfer .list false)
  | "deque_into_iter" => some (transfer .deque true)
  | "deque_into_remaining" => some (transfer .deque false)
  | "heap_into_vector" => some (transfer .dense false)
  | "map_into_projection_pairs" => some (transfer .into false)
  | "btree_into_projection_pairs" => some (transfer .treeInto false)
  | _ => none

def registry : Registry := fun name args => lookup name args.length <|> sizes name <|> movement name
end Storage
end Catalog

end ViveProofs.Libraries.Authored
