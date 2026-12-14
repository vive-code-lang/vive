-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ExclusiveSlices.Lines
import ViveProofs.CoreSyntax.StorageOp.Selection

/-! Exclusive child operations use the first declared span for
    the receiver. Some become calls carrying an element type,
    others become a direct instruction on the backing owner. -/
namespace ViveProofs.CoreSyntax.StorageOp.Early
open Vive.Core
open ExclusiveSlices (Child)

def ChildUse (children : List Child) (name : String) (emit : Child → Line) (out : Line) :=
  ∃ c, First children Child.name name c ∧ out = emit c

def measure (children : List Child) (name dst : String) (rest : List String) (src out : Line) :=
  ChildUse children name (fun c => {src with content := ["set",dst,c.count] ++ rest}) out ∨
    (∀ c ∈ children, c.name ≠ name) ∧ out = src

def call (n : ExclusiveSlices.Names) (target : String) (c : Child) (xs : List String) (src : Line) :=
  {src with content := ["call",target ++ "<" ++ c.elem.spelling ++ ">","with",n.root,c.first,c.count] ++ xs
            resolvedCall := some [c.elem]}

def Effect (n : ExclusiveSlices.Names) (children : List Child) (src out : Line) : List String → Prop
  | "buffer.repeat" :: dst :: count :: seed :: rest =>
    out = {src with content := ["call",n.root ++ "_repeat","with",dst,count,seed] ++ rest}
  | "slice.view" :: dst :: k :: rest =>
    ChildUse children k (fun c => {src with content := ["slice.open",dst,n.root,c.first,c.count] ++ rest}) out
  | "slice.exchange" :: k :: i :: item :: rest =>
    ChildUse children k (fun c => call n n.exchange c (i::item::rest) src) out
  | "slice.swap" :: k :: i :: j :: rest =>
    ChildUse children k (fun c => call n n.swap c (i::j::rest) src) out
  | "slice.reverse" :: k :: rest =>
    ChildUse children k (fun c => {src with content := ["buffer.reverse_range",n.root,c.first,c.count] ++ rest}) out
  | "slice.len" :: dst :: k :: rest | "read.place" :: dst :: k :: "len" :: rest =>
    measure children k dst rest src out
  | _ => out = src

inductive Kind where
  | fill | view | exchange | swap | reverse
  deriving DecidableEq

def Kind.verb : Kind → String
  | .fill => "buffer.repeat"
  | .view => "slice.view"
  | .exchange => "slice.exchange"
  | .swap => "slice.swap"
  | .reverse => "slice.reverse"

def calls := ["call","edit.call","split.call","ranges.call","#window"]

def verbs := [Kind.fill,Kind.view,Kind.exchange,Kind.swap,Kind.reverse].map Kind.verb

def Inert (ln : Line) := ln.words.headD "" ∉ calls ∧ ln.words.headD "" ∉ verbs

end ViveProofs.CoreSyntax.StorageOp.Early
