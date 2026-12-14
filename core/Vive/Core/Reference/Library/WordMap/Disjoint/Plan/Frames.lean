-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Disjoint.Plan.State
import Vive.Core.Reference.Library.Adapter.Flow.Reader

namespace Vive.Core.Reference.Library.WordMap.Disjoint.Plan
open Adapter
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K]

inductive Mark where
  | n | i | j | next | checked | slot | marker | prior
  deriving DecidableEq
inductive Data where
  | map | queries | positions | recorded | query | bucket
  deriving DecidableEq
abbrev Slot := Symbol Mark Data
abbrev Frame := Template Mark Data
def obj (v : Data) : Slot := .object v
def reg (m : Mark) : Slot := .word (.ref m)
def zero : Slot := .word (.lit 0)
def args : Frame := #[obj .map,obj .queries,obj .positions]

def env (x : Cursor K) (units : Nat) : Env Mark Data where
  scalar
    | .n => x.r.n.toUInt64 | .i => x.i.toUInt64 | .j => x.j.toUInt64
    | .next => (x.i+1).toUInt64 | .checked => (x.j+1).toUInt64
    | .slot => x.call.slot | .marker => x.marker | .prior => x.prior
  object
    | .map => .reference x.r.map | .queries => x.r.view
    | .positions => x.owner x.i | .recorded => x.owner (x.i+1)
    | .query => .reference (KeyForm.stored x.call.query) | .bucket => .reference x.call.bucket
  policy := x.r.policy
  memory _ := x.mem
  saved := x.saved
  units := units

def units (k : Phase) (x : Cursor K) := if k matches .lookup _ then x.call.work else 0
variable (K) in
def world (k : Phase) (x : Group K k) := env x.val (units k x.val)
def outer (store : Data) (i : Slot) : Flow.Site Frame Nat :=
  ⟨2,#[obj .map,obj .queries,obj store,reg .n,.saved 4,i,.saved 6,.saved 7,
       .saved 8,.vacant,.saved 10,.saved 11,.saved 12,.saved 13],0⟩
def inner (j : Slot) : Flow.Site Frame Nat :=
  ⟨11,#[obj .map,obj .queries,obj .positions,reg .n,.saved 4,reg .i,reg .marker,.saved 7,
        .saved 8,.vacant,.saved 10,.saved 11,j,.saved 13],0⟩
def site : Phase → Flow.Site Frame Nat
  | .start => ⟨0,args.enter 11,0⟩
  | .done | .lookup _ => outer .positions (reg .i)
  | .write | .scan _ => inner (reg .j)
def target : Phase → Flow.Target Frame Nat
  | .start => .more (outer .positions zero)
  | .done => .done ⟨true,args,0⟩
  | .lookup true => .more (inner zero)
  | .lookup false | .write => .more (outer .recorded (reg .next))
  | .scan true => .done ⟨false,args,0⟩
  | .scan false => .more (inner (reg .checked))
def answer (x : Cursor K) : Flow.End Slots Memory :=
  ⟨x.stop==x.r.n,x.args x.stop,x.mem⟩
def potential (k : Phase) (x : Cursor K) :=
  match k with
  | .start => x.work+2
  | .done | .lookup _ => x.work+1
  | .write | .scan _ => x.later+(x.i-x.j)+2
variable (K) in
def scheme : Flow.Scheme (Group K) Mark Data :=
  ⟨world K,site,fun _ x => answer x.val,fun k x => potential k x.val,target⟩
end Vive.Core.Reference.Library.WordMap.Disjoint.Plan
