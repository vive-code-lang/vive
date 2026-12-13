-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Resize.Phase

/-! The cursor tracks only the storage, head, capacity, current
    physical position and number of edits left. Scalar arguments
    remain snapshots. Reserve may change the head and capacity. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Resize
open Adapter

inductive Mark where | target | value | oldHead | oldCap | head | cap | len | count | dec | inc | sum | pos
  deriving DecidableEq
inductive State where | original | shrunk | prepared | cur | next | value | item
  deriving DecidableEq
def State.head : State → Mark | .original | .shrunk => .oldHead | _ => .head
def State.cap : State → Mark | .original | .shrunk => .oldCap | _ => .cap
abbrev Frame := Structured Mark State
abbrev Slot := Symbol Mark (Payload Mark State)
def reg (k : Mark) : Slot := .word (.ref k)
def obj (k : State) : Slot := .object (.atom k)
def pack (k : State) : Slot := .object (.tuple [.atom k,.word (.ref k.head)])
def seed (α : Type) [Resident α] : Slot := Resident.symbol α .value .value
def args (α : Type) [Resident α] (k : Kind) (s : State) : Frame :=
  if k = .cut then #[pack s,reg .target] else #[pack s,reg .target,seed α]
def mid (α : Type) [Resident α] (k : Kind) (s : State) (p : Number Mark) (n : Mark) : Frame := match k with
  | .cut => #[.vacant,reg .target,.word p,.saved 3,obj s,reg s.head,.saved 6,reg s.cap,reg n]
  | .resize => #[.vacant,reg .target,seed α,.word p,obj s,reg s.head,.saved 6,reg n,reg s.cap,.saved 9,.saved 10]
def forward (wrap : Bool) : Number Mark := if wrap then .lit 0 else .ref .inc

def site (α : Type) [Resident α] (k : Kind) : Phase → Flow.Site Frame Nat
  | .start _ => ⟨0,(args α k .original).enter k.locals,0⟩
  | .loop _ => ⟨k.pc,mid α k .cur (.ref .pos) .count,0⟩
def Kind.changed (k : Kind) := if k = .cut then 1 else 0
def dest (α : Type) [Resident α] (k : Kind) : Phase → Flow.Target Frame Nat
  | .start .same => .done ⟨true,args α k .original,0⟩
  | .start .cut => if k = .resize then .done ⟨true,args α k .shrunk,1⟩ else .more ⟨k.pc,mid α k .original (.ref .pos) .count,0⟩
  | .start (.grow b) =>
    if k = .cut then .done ⟨true,args α k .original,0⟩ else
    if b then .more ⟨k.pc,mid α k .prepared (.ref .pos) .count,1⟩ else .done ⟨false,args α k .prepared,1⟩
  | .loop .done => .done ⟨true,args α k .next,k.changed⟩
  | .loop (.more b) => .more ⟨k.pc,mid α k .next (forward b) .dec,k.changed⟩

def ring (k : Kind) : (s : Phase) → Input α k s → Ring α
  | .start _,x => if k = .resize then (reserve x.val).deq else x.val.deq
  | .loop _,x => x.val.r.deq
def index (k : Kind) : (s : Phase) → Input α k s → Nat
  | .start _,x => if k = .resize then x.val.deq.len else target x.val
  | .loop _,x => x.val.i
def rem (k : Kind) : (s : Phase) → Input α k s → Nat
  | .start _,x => if k = .resize then need x.val else excess x.val
  | .loop _,x => x.val.rem
def image (k : Kind) : (s : Phase) → Input α k s → Bool → Image α
  | .start _,x,_ => x.val.deq.image
  | .loop _,x,b => x.val.gap (if b then x.val.i+1 else x.val.i)

def payment (k : Kind) : (s : Phase) → Input α k s → Memory
  | .start .cut,x => (prefixState x.val).mem
  | .start _,x => (reserve x.val).mem
  | .loop _,x => x.val.after

def values (k : Kind) (s : Phase) (x : Input α k s) : Env Mark State :=
  let r := request k s x
  let v := ring k s x
  let i := index k s x
  { scalar
      | .target => r.a | .value => Resident.number r.item
      | .oldHead => r.deq.head.toUInt64 | .oldCap => r.deq.cap.toUInt64
      | .len => r.deq.len.toUInt64 | .head => v.head.toUInt64 | .cap => v.cap.toUInt64
      | .count => (rem k s x).toUInt64 | .dec => (rem k s x-1).toUInt64
      | .sum => (v.head+i).toUInt64 | .pos => (v.pos i).toUInt64 | .inc => (v.pos i+1).toUInt64
    object
      | .item => Resident.value (v.get i)
      | .value => Resident.value r.item
      | .original => r.deq.image.storage
      | .shrunk => (shrunk r).image.storage
      | .prepared => (reserve r).deq.image.storage
      | .cur => (image k s x false).storage
      | .next => (image k s x true).storage
    policy := r.policy
    memory t := if t = 0 then r.mem else payment k s x
    saved := saved k s x
    units := units k s x }

abbrev env (k : Kind) (s : Phase) := World.structured (values (α:=α) k s)
theorem seed_value (x : Input α k s) :
    (env k s x).value (seed α) = some (Resident.value (request k s x).item) :=
  Resident.rendered (values k s x) _ rfl rfl

def scheme (k : Kind) : Flow.Scheme (Input α k) Mark (Payload Mark State) where
  world := env k
  site := site α k
  target := dest α k
  result := goal k
  potential := potential k

def view (k : Kind) (r : Offer α) (store : Value) (h c p n : UInt64) (slots : Slots) (m : Memory) : Flow.Site Slots Memory :=
  let f := match k with
    | .cut => #[none,word r.a,word p,slots[3]!,some store,word h,slots[6]!,word c,word n]
    | .resize => #[none,word r.a,some (Resident.value r.item),word p,some store,word h,slots[6]!,word n,word c,slots[9]!,slots[10]!]
  ⟨k.pc,f,m⟩

theorem render (k : Kind) (s : Phase) (x : Input α k s) (t : State) (p : Number Mark) (n : Mark) (slots : Slots) (m : Nat) :
    let e := env k s x
    (Flow.Site.mk k.pc (mid α k t p n) m).eval (e.withSaved slots) =
      view k (request k s x) ((values k s x).object t) (e.scalar t.head) (e.scalar t.cap) (e.number p) (e.scalar n) slots (e.memory m) := by
  unfold view
  have same : ((env k s x).withSaved slots).value (seed α) = (env k s x).value (seed α) := by
    unfold seed Resident.symbol Resident.payload; split <;> rfl
  rw [←seed_value x,←same]
  cases k <;> cases p <;> rfl

theorem present (x : Run α k) :
    (scheme k).invariant.state ⟨_,node x⟩ =
      view k x.r (x.gap x.i).storage x.r.deq.head.toUInt64 x.r.deq.cap.toUInt64 (x.r.deq.pos x.i).toUInt64 x.rem.toUInt64 x.saved x.r.mem :=
  render k _ (node x) .cur (.ref .pos) .count x.saved 0

end Resize

end Vive.Core.Reference.Library.WordDeque
