-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Resize.Phase

/-! The cursor tracks only the storage, head, capacity, current
    physical position and number of edits left. Scalar arguments
    remain snapshots. Reserve may change the head and capacity. -/
namespace Vive.Core.Reference.Library.WordDeque

namespace Resize
open Adapter

inductive Mark where | target | value | oldHead | oldCap | head | cap | len | count | dec | inc | sum | pos | item
  deriving DecidableEq
inductive State where | original | shrunk | prepared | cur | next
  deriving DecidableEq
def State.head : State → Mark | .original | .shrunk => .oldHead | _ => .head
def State.cap : State → Mark | .original | .shrunk => .oldCap | _ => .cap
abbrev Frame := Structured Mark State
abbrev Slot := Symbol Mark (Payload Mark State)
def reg (k : Mark) : Slot := .word (.ref k)
def obj (k : State) : Slot := .object (.atom k)
def pack (k : State) : Slot := .object (.tuple [.atom k,.word (.ref k.head)])
def args (k : Kind) (s : State) : Frame :=
  if k = .cut then #[pack s,reg .target] else #[pack s,reg .target,reg .value]
def mid (k : Kind) (s : State) (p : Number Mark) (n : Mark) : Frame := match k with
  | .cut => #[.vacant,reg .target,.saved 2,obj s,reg s.head,.saved 5,reg s.cap,.word p,reg n]
  | .resize => #[.vacant,reg .target,reg .value,obj s,reg s.head,.saved 5,reg n,reg s.cap,.word p,.saved 9,.saved 10]
def forward (wrap : Bool) : Number Mark := if wrap then .lit 0 else .ref .inc

def site (k : Kind) : Phase → Flow.Site Frame Nat
  | .start _ => ⟨0,(args k .original).enter k.locals,0⟩
  | .loop _ => ⟨k.pc,mid k .cur (.ref .pos) .count,0⟩
def dest (k : Kind) : Phase → Flow.Target Frame Nat
  | .start .same => .done ⟨true,args k .original,0⟩
  | .start .cut => if k = .resize then .done ⟨true,args k .shrunk,0⟩ else .more ⟨k.pc,mid k .original (.ref .pos) .count,0⟩
  | .start (.grow b) =>
    if k = .cut then .done ⟨true,args k .original,0⟩ else
    if b then .more ⟨k.pc,mid k .prepared (.ref .pos) .count,1⟩ else .done ⟨false,args k .prepared,1⟩
  | .loop .done => .done ⟨true,args k .next,0⟩
  | .loop (.more b) => .more ⟨k.pc,mid k .next (forward b) .dec,0⟩

def ring (k : Kind) : (s : Phase) → Input k s → Ring
  | .start _,x => if k = .resize then (reserve x.val).deq else x.val.deq
  | .loop _,x => x.val.r.deq
def index (k : Kind) : (s : Phase) → Input k s → Nat
  | .start _,x => if k = .resize then x.val.deq.len else target x.val
  | .loop _,x => x.val.i
def rem (k : Kind) : (s : Phase) → Input k s → Nat
  | .start _,x => if k = .resize then need x.val else excess x.val
  | .loop _,x => x.val.rem
def image (k : Kind) : (s : Phase) → Input k s → Bool → Image
  | .start _,x,_ => x.val.deq.image
  | .loop _,x,b => x.val.gap (if b then x.val.i+1 else x.val.i)

def values (k : Kind) (s : Phase) (x : Input k s) : Env Mark State :=
  let r := request k s x
  let v := ring k s x
  let i := index k s x
  { scalar
      | .target => r.a | .value => r.b
      | .oldHead => r.deq.head.toUInt64 | .oldCap => r.deq.cap.toUInt64
      | .len => r.deq.len.toUInt64 | .head => v.head.toUInt64 | .cap => v.cap.toUInt64
      | .count => (rem k s x).toUInt64 | .dec => (rem k s x-1).toUInt64
      | .sum => (v.head+i).toUInt64 | .pos => (v.pos i).toUInt64 | .inc => (v.pos i+1).toUInt64
      | .item => v.get i
    object
      | .original => r.deq.image.storage
      | .shrunk => (shrunk r).image.storage
      | .prepared => (reserve r).deq.image.storage
      | .cur => (image k s x false).storage
      | .next => (image k s x true).storage
    policy := r.policy
    memory t := if t = 0 then r.mem else (reserve r).mem
    saved := saved k s x
    units := units k s x }

abbrev env (k : Kind) (s : Phase) := World.structured (values k s)
def scheme (k : Kind) : Flow.Scheme (Input k) Mark (Payload Mark State) where
  world := env k
  site := site k
  target := dest k
  result := goal k
  potential := potential k

def view (k : Kind) (r : Request) (store : Value) (h c p n : UInt64) (slots : Slots) (m : Memory) : Flow.Site Slots Memory :=
  let f := match k with
    | .cut => #[none,word r.a,slots[2]!,some store,word h,slots[5]!,word c,word p,word n]
    | .resize => #[none,word r.a,word r.b,some store,word h,slots[5]!,word n,word c,word p,slots[9]!,slots[10]!]
  ⟨k.pc,f,m⟩

theorem render (k : Kind) (s : Phase) (x : Input k s) (t : State) (p : Number Mark) (n : Mark) (slots : Slots) (m : Nat) :
    let e := env k s x
    (Flow.Site.mk k.pc (mid k t p n) m).eval (e.withSaved slots) =
      view k (request k s x) ((values k s x).object t) (e.scalar t.head) (e.scalar t.cap) (e.number p) (e.scalar n) slots (e.memory m) := by
  cases k <;> cases p <;> rfl

theorem present (x : Run k) :
    (scheme k).invariant.state ⟨_,node x⟩ =
      view k x.r (x.gap x.i).storage x.r.deq.head.toUInt64 x.r.deq.cap.toUInt64 (x.r.deq.pos x.i).toUInt64 x.rem.toUInt64 x.saved x.r.mem :=
  render k _ (node x) .cur (.ref .pos) .count x.saved 0

end Resize

end Vive.Core.Reference.Library.WordDeque
