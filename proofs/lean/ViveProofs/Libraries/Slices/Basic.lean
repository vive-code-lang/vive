-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Slices.Split

namespace ViveProofs.Libraries.Slices

open Vive.Core Reference Library IndexedSort

inductive Basic where
  | region | get | empty | first | last
  | atIndex | splitFirst | splitLast
  | vector | whole
  deriving DecidableEq

namespace Basic

def all : List Basic := [.vector,.whole,.region,.get,.empty,.first,.last,.atIndex,.splitFirst,.splitLast]

def name : Basic → String
  | .region => "slice_sub"
  | .get => "slice_get"
  | .empty => "slice_is_empty"
  | .first => "slice_first"
  | .last => "slice_last"
  | .atIndex => "slice_split_at"
  | .splitFirst => "slice_split_first"
  | .splitLast => "slice_split_last"
  | .vector => "vector_slice"
  | .whole => "vector_as_slice"

def code : Basic → List Instr
  | .region => Region.code
  | .get => Item.getBody
  | .empty => Item.emptyBody
  | .first => Item.firstBody
  | .last => Item.lastBody
  | .atIndex => Split.atBody
  | .splitFirst => Split.firstBody
  | .splitLast => Split.lastBody
  | .vector => Region.code
  | .whole => Region.wholeBody

def locals : Basic → Nat
  | .region => 1
  | .get => 0
  | .empty => 1
  | .first => 0
  | .last => 1
  | .atIndex => 2
  | .splitFirst => 1
  | .splitLast => 1
  | .vector => 1
  | .whole => 1

def signature (t : Ty) : Basic → List Ty
  | .region => [.slice t,.word,.word,.slice t]
  | .get => [.slice t,.word,.ref t]
  | .empty => [.slice t,.word]
  | .first => [.slice t,.ref t]
  | .last => [.slice t,.ref t]
  | .atIndex => [.slice t,.word,.slice t,.slice t]
  | .splitFirst => [.slice t,.ref t,.slice t]
  | .splitLast => [.slice t,.ref t,.slice t]
  | .vector => [.ref (.buf t),.word,.word,.slice t]
  | .whole => [.ref (.buf t),.slice t]

end Basic

end ViveProofs.Libraries.Slices
