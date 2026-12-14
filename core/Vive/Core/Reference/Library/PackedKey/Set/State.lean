-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Set.Model

namespace Vive.Core.Reference.Library.PackedKey.Set
open Adapter
open SetProbe (Obj Phase)
open WordSet (mask dirs encode)
abbrev Input (k : Phase) := {x : Cursor // SetProbe.claim x.scan k}
def entered (r : Request) : Sigma Input := ⟨.enter,Cursor.begin_ r,rfl⟩
def node (x : Cursor) : Sigma Input :=
  if h : x.scan.xs=[] then
    if z : x.scan.r.cap=0 then ⟨.empty,x,z,h⟩ else ⟨.stop,x,x.scan.either.resolve_left z,h⟩
  else ⟨.visit (x.scan.r.accept x.scan.fst),x,h,rfl⟩

inductive Mark where | mask | dirs | hash | home | ptr | idx | next | top | free
  deriving DecidableEq
abbrev Part := Payload Mark Obj
abbrev Slot := Symbol Mark Part
abbrev Frame := Structured Mark Obj
def reg (m : Mark) : Slot := .word (.ref m)
def field (m : Mark) : Part := .word (.ref m)
def ref (k : Obj) : Slot := .object (.ref (.atom k))
def values (x : Cursor) : Env Mark Obj where
  scalar
    | .mask => mask x.req.t.cap
    | .dirs => (dirs x.req.t.cap).toUInt64
    | .hash => ContentKey.digest x.req.r.key
    | .home => (keys.home x.req.t.cap x.req.r.key).toUInt64
    | .ptr => x.scan.at_
    | .idx => x.scan.fst.toUInt64
    | .next => (dirs x.req.t.cap+x.scan.fst).toUInt64
    | .top => x.req.t.top.toUInt64
    | .free => x.req.t.links WordSet.vacant
  object
    | .cells => x.req.t.row.storage
    | .meta => x.req.t.dir.owner
    | .key => .byteView x.req.r.view
    | .item => ContentKey.stored x.scan.item
  memory _ := x.req.r.mem
  policy := x.req.r.policy
  saved := x.scan.saved
  units := x.req.count

def env (k : Phase) (x : Input k) := values x.val
abbrev world (k : Phase) := World.structured (env k)
def owner : Slot := .object (.ref (.tuple [.atom .cells,.atom .meta,field .mask,field .top,field .free]))
def view : Slot := .object (.atom .key)
def frame (p i k : Slot := .vacant) : Frame := #[owner,view,p,i,k]
def mid (p : Mark) : Flow.Site Frame Nat :=
  ⟨4,#[owner,view,.vacant,.vacant,.vacant,reg .hash,ref .cells,ref .meta,reg .mask,reg p,.saved 10,reg .dirs,.saved 12],0⟩
def site : Phase → Flow.Site Frame Nat
  | .enter => ⟨0,(frame .vacant).enter 8,0⟩
  | _ => mid .ptr
def dst : Phase → Flow.Target Frame Nat
  | .enter => .more (mid .home)
  | .visit true => .done ⟨true,frame (reg .ptr) (reg .idx) (ref .item),0⟩
  | .visit false => .more (mid .next)
  | _ => .done ⟨false,frame .vacant,0⟩
def scheme : Flow.Scheme Input Mark Part where
  world := world
  site := site
  result _ x := x.val.answer
  potential k x := if k=Phase.enter then x.val.req.count+1+x.val.scan.work else x.val.scan.work
  target := dst

end Vive.Core.Reference.Library.PackedKey.Set
