-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.VisitBinding
import Vive.Core.Reference.Library.Collection.Linked.Pointer
import Vive.Core.Reference.Library.Collection.Stages

/-! Symbolic arena fields correspond independently to each resident
    array, link owner and directory word. Storage edits preserve
    this correspondence through successive stages. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Code
open Stages
structure Image where
  data : Term
  ptr : Term
  front : Scalar
  back : Scalar
  top : Scalar
  free : Scalar
def old := Image.mk (store rows) (store links) head tail top free
def Image.pack (m : Image) := tuple [m.data,m.ptr,bits m.front,bits m.back,bits m.top,bits m.free]
def offset (h : Scalar) (rev : Bool) := if rev then (h-1) <<< (1 : Scalar) else address h false
def pointer (h : Scalar) (back : Bool) := compute (.word links) (offset h back) 0
def neighbor (h : Scalar) (back : Bool) := check (.fits links (offset h back) 1) (pointer h back)
def writeOp (m : Image) (n : Scalar) (b : Bool) (v : Scalar) := Mutation.Request.mk .write (capture m.ptr) (offset n b) (.bits v)
def write (m : Image) (n : Scalar) (b : Bool) (v : Scalar) :=
  let request := writeOp m n b v
  check (.edit request) {m with ptr:=request.revised}
def redirect (m : Image) (n : Scalar) (b : Bool) (v : Scalar) : Work Image :=
  .branch (.cmp .eq n 0) (ready (if b then {m with back:=v} else {m with front:=v})) (write m n b v)
def connect (m : Image) (l k : Scalar) := Stages.step (redirect m l false k) (fun out => redirect out k true l)
def vacate (m : Image) (n : Scalar) :=
  let req := Mutation.Request.mk .vacate (capture m.data) (n-1) (.bits 0)
  check (.edit req) ({m with data:=req.revised},req.removed)
def occupy (m : Image) (n : Scalar) :=
  let req := Mutation.Request.mk .occupy (capture m.data) (n-1) (capture incoming)
  check (.edit req) {m with data:=req.revised}
end Code

structure Frame (x : Context) (m : Code.Image) (a : Arena) : Prop where
  rows : value x.input m.data=backing a
  ptr : value x.input m.ptr=Value.owner a.id a.links
  front : evaluate x.input m.front=a.front
  back : evaluate x.input m.back=a.back
  top : evaluate x.input m.top=a.top
  free : evaluate x.input m.free=a.vacant
theorem Frame.original (x : Context) : Frame x Code.old x.arena := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem Frame.pack (h : Frame r m a) : value r.input m.pack=a.pack := by
  have all (xs : List Term) : value r.input (tuple xs)=Value.record (xs.map (value r.input)) := Adapter.Payload.value_tuple ..
  simp only [Code.Image.pack,all,List.map_cons,List.map_nil,Laws.evalBits,h.rows,h.ptr,h.front,h.back,h.top,h.free]; rfl
end Linked

end Vive.Core.Reference.Library.Collection
