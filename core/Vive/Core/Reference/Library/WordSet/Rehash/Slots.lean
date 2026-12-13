-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Rehash.Phase

/-! The rehash frame carries both owners during staging.
    At a loop head the live words name the requested size,
    input position and (during compaction) output position. -/
namespace Vive.Core.Reference.Library.WordSet.Rehash

open Adapter
open WordDeque (Image)
inductive Mark where
  | oldMask | oldCap | top | free | cap | dirs | size | mask
  | i | j | inc | add | key | hash | head | follow | addr
  deriving DecidableEq
inductive Obj where
  | old | orig | src | cells | dir | key | taken | put | head | meta
  deriving DecidableEq
abbrev Slot := Symbol Mark Obj
abbrev Frame := Template Mark Obj
def zero : Slot := .word (.lit 0)
def reg (n : Mark) : Slot := .word (.ref n)
def obj (n : Obj) : Slot := .object n
def vars (r : Input) (t : Table) (src : Image) (i : Nat) (key : UInt64) (saved : Slots) (mem : Nat → Memory) : Env Mark Obj where
  scalar
    | .oldMask => mask r.t.cap | .oldCap => r.t.cap.toUInt64 | .top => r.t.top.toUInt64 | .free => r.t.links vacant
    | .cap => r.cap.toUInt64 | .dirs => (dirs r.cap).toUInt64 | .size => (words r.cap).toUInt64 | .mask => mask r.cap
    | .i => i.toUInt64 | .j => t.top.toUInt64 | .inc => encode i | .add => encode t.top
    | .key => key | .hash => hash key | .head => (bucket t.cap key).toUInt64
    | .follow => t.links (home t.cap key) | .addr => (dirs t.cap+t.top).toUInt64
  object
    | .old => r.t.row.storage | .orig => r.t.dir.owner
    | .src => src.storage | .cells => t.row.storage | .dir => t.dir.owner
    | .key => .reference (.word key) | .taken => (src.take i).storage | .put => (t.row.put t.top key).storage
    | .head => (Supply.newHead t key).owner | .meta => (Supply.prepend t key).owner
  policy := r.policy
  saved := saved
  memory := mem

def pre (r : Input) (d : Bool) :=
  vars r (r.first d) (r.t.row.extend r.cap) 0 0 #[] (fun m => match m with
    | 0 => r.mem | 1 => r.directory | 2 => r.staged d | _ => Reference.release r.dir.owner r.grow.2)
def local_ (x : Cursor d) :=
  let m := x.src.staged d
  vars x.src x.acc x.orig x.i x.key x.saved (fun n => match n with
    | 0 => m | 1 => Alloc.charge m x.src.t.cap | _ => x.src.release d m)
def fields : (k : Phase) → World (Group k) Mark Obj
  | .enter s,x => pre x.val s.dense
  | .visit _ _,x => local_ x.val
abbrev startEnv (s : Status) := fields (.enter s)
abbrev scan (v : Kind d) := fields (.visit d v)
def full (row dir m t f : Slot) : Frame := #[row,dir,m,t,f,reg .cap]
def input := full (obj .old) (obj .orig) (reg .oldMask) (reg .top) (reg .free)
def finish (d : Bool) := full (obj (if d then .src else .cells)) (obj .dir) (reg .mask)
  (if d then reg .top else reg .j) (if d then reg .free else zero)
def pc (d : Bool) := if d then 13 else 37
def frame (d : Bool) (saved : Nat → α) (src orig m t f n cells dir mask dirs i j : α) :=
  #[src,orig,m,t,f,n,if d then saved 6 else cells,dir,mask,saved 9,saved 10,saved 11,
    saved 12,dirs,i,saved 15,saved 16,saved 17,if d then saved 18 else j,saved 19,saved 20,saved 21,saved 22,saved 23]
def mid (d : Bool) (source rows directory : Obj) (i j : Slot) (memory : Nat) : Flow.Site Frame Nat :=
  ⟨pc d,frame d .saved (obj source) (obj .orig) (reg .oldMask) (reg .top) (reg .free) (reg .cap)
    (obj rows) (obj directory) (reg .mask) (reg .dirs) i j,memory⟩
def site : Phase → Flow.Site Frame Nat
  | .enter _ => ⟨0,input.enter 18,0⟩
  | .visit d _ => mid d .src .cells .dir (reg .i) (reg .j) 0
def target : Phase → Flow.Target Frame Nat
  | .enter .keep => .done ⟨true,input,0⟩
  | .enter .dir => .done ⟨false,input,1⟩
  | .enter .row => .done ⟨false,input,3⟩
  | .enter (.alloc _) => .done ⟨false,input,2⟩
  | .enter (.move k) => .more (mid k.dense (if k.dense then .src else .old) .cells .dir zero zero 2)
  | .visit d .stop => .done ⟨true,finish d,2⟩
  | .visit false .gap => .more (mid false .src .cells .dir (reg .inc) (reg .j) 0)
  | .visit d .word => .more (mid d (if d then .src else .taken) .put .meta (reg .inc) (reg .add) 0)

def goal (x : Cursor d) : Flow.End Slots Memory := ⟨true,args x.done x.src.cap,x.src.release d (x.src.staged d)⟩
def out (r : Input) (s : Status) : Flow.End Slots Memory :=
  let o := r.outcome s; ⟨o.ok,args o.t r.cap,o.mem⟩
def scheme : Flow.Scheme Group Mark Obj where
  world := fields
  site := site
  target := target
  potential
    | .enter _,x => x.val.t.top+2
    | .visit _ _,x => x.val.todo.length+1
  result
    | .enter s,x => out x.val s
    | .visit _ _,x => goal x.val

theorem next_policy (x : Cursor d) : scheme.invariant.policy (visit x)=x.src.policy := rfl
theorem next_cost (x : Cursor d) : scheme.invariant.potential (visit x)=x.todo.length+1 := rfl
theorem next_result (x : Cursor d) : scheme.invariant.result (visit x)=goal x := rfl
theorem next_state (x : Cursor d) : scheme.invariant.state (visit x) =
    (mid d .src .cells .dir (reg .i) (reg .j) 0).eval (local_ x) := rfl

end Vive.Core.Reference.Library.WordSet.Rehash
