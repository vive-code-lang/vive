-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Placement
import Vive.Core.Reference.Library.Collection.Linked.Install

/-! Write the two connections from a chosen split to the
    obtained physical handle. A storage refusal returns the
    same item alongside the retained arena. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Placement.Code
open Stages
def flag := arg "before"
def end_ (back : Bool) := if back then (Linked.Code.tail,(0 : Scalar)) else (0,Linked.Code.head)
def offset (b : Bool) := Linked.Code.address Linked.Code.current b
def neighbor (b : Bool) := Linked.Code.near Linked.Code.current b
def current (b : Bool) :=
  let pair := if b then (neighbor b,Linked.Code.current) else (Linked.Code.current,neighbor b)
  check (.fits Linked.Code.links (offset b) 1) pair
def choose (f : Bool → Work α) := Adapter.Diagram.branch (Question.cmp .eq flag 0) (f false) (f true)
def fromCursor :=
  Adapter.Diagram.branch (Question.cmp .eq Linked.Code.current 0) (choose (ready ∘ end_)) (choose current)
def pair : Mode → Work (Scalar × Scalar) | .push b => ready (end_ b) | .cursor => fromCursor
def prepare (l r : Scalar) (route : Select.Choice) :=
  if route.ok then
    Stages.step (Install.merge route l r) fun image => ready {route.toStage with image}
  else ready route.toStage
def run (m : Mode) := Stages.step (pair m) fun (l,r) => Stages.step Select.choose (prepare l r)
def fields (c : Bool) (img : Linked.Code.Image) (ok : Bool) : Fields :=
  let t := if ok then none else some Linked.Code.incoming
  if c then [some (Linked.Code.cursor img.pack Linked.Code.current),t,some (bits flag)]
  else [some img.pack,t]
def emit (c : Bool) (s : Reserve.Stage) : Tree Outcome := .leaf ⟨s.ok,fields c s.image s.ok,s.trace⟩
def contract (m : Mode) : Contract :=
  let cursor := cursor_ m
  ⟨fields cursor Linked.Code.old false,Stages.finish (run m) (emit cursor)⟩
end Placement.Code
end Linked

end Vive.Core.Reference.Library.Collection
