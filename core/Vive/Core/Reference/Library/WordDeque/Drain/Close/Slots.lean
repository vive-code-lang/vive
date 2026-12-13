-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Drain.Close.Phase

/-! The active site has both physical positions normalized and
    the final head already selected. The unused range endpoints
    and arithmetic temporaries are private scratch. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Drain.Close
open Adapter

inductive Mark where
  | head | first | stop | front | back | width | len | suffix | cap
  | addSrc | addDst | start | sum | moved | src | dst | stride | count | sub | src' | dst'
  deriving DecidableEq
abbrev Frame := Structured Mark Bool
abbrev Slot := Symbol Mark (Payload Mark Bool)
def obj (b : Bool) : Slot := .object (.atom b)
def reg (n : Mark) : Slot := .word (.ref n)
def drain : Slot := .object (.tuple [.atom false,.word (.ref .head),.word (.ref .first),.word (.ref .stop),.word (.ref .front),.word (.ref .back)])
def owner (b : Bool) (m : Mark) : Slot := .object (.tuple [.atom b,.word (.ref m)])
def input : Frame := #[drain,.vacant]
def output (b : Bool) (h : Mark) : Frame := #[.vacant,owner b h]
def mid (q : Bool) (h a b n : Mark) (stride : Number Mark) : Frame :=
  #[.vacant,.vacant,.saved 2,reg .cap,reg a,reg b,reg n,.word stride,obj q,reg h,
    .saved 10,.saved 11,.saved 12,.saved 13,.saved 14,.saved 15,.saved 16]
def head : Side → Mark | .front => .moved | .back => .head
def sizeKey : Side → Mark | .front => .first | .back => .suffix
def speed : Side → Number Mark | .front => .ref .stride | .back => .lit 1
def targetKey : Side → Mark | .front => .addDst | .back => .start
def site : Phase → Flow.Site Frame Nat
  | .start _ => ⟨0,input.enter 15,0⟩
  | .loop .. => ⟨23,mid false .moved .src .dst .count (.ref .stride),0⟩
def target : Phase → Flow.Target Frame Nat
  | .start .busy => .done ⟨false,input,0⟩
  | .start .same => .done ⟨true,output false .head,0⟩
  | .start (.travel s false) => .done ⟨true,output false (head s),0⟩
  | .start (.travel s true) => .more ⟨23,mid false (head s) .src .dst (sizeKey s) (speed s),0⟩
  | .loop _ false => .done ⟨true,output true .moved,0⟩
  | .loop _ true => .more ⟨23,mid true .moved .src' .dst' .sub (.ref .stride),0⟩

def image : (k : Phase) → Input α k → Bool → Image α
  | .start _,x,_ => x.val.d.image
  | .loop ..,x,b => if b then x.val.after else x.val.image
def gap : (k : Phase) → Input α k → Nat
  | .start _,x => x.val.d.selected.first
  | .loop ..,x => x.val.k
def fromArg : (k : Phase) → Input α k → UInt64
  | .start t,x => startSrc x.val.d (Phase.start t).dir
  | .loop ..,x => (x.val.v.pos x.val.source+x.val.speed).toUInt64
def toArg : (k : Phase) → Input α k → UInt64
  | .start t,x => startDst x.val.d (Phase.start t).dir
  | .loop ..,x => (x.val.v.pos x.val.target+x.val.speed).toUInt64

def values (k : Phase) (x : Input α k) : Env Mark Bool :=
  let d := (ctx k x).d
  let v := d.v
  let i := gap k x
  let s := k.dir
  {scalar
    | .head => v.head.toUInt64 | .cap => v.cap.toUInt64 | .len => d.count.toUInt64
    | .first => d.selected.first.toUInt64 | .stop => d.selected.stop.toUInt64
    | .front => d.unread.first.toUInt64 | .back => d.unread.stop.toUInt64
    | .width => d.width.toUInt64 | .suffix => d.excess.toUInt64
    | .addSrc => fromArg k x | .addDst => toArg k x | .start => target1 d
    | .sum => (v.head+d.width).toUInt64 | .moved => (destHead d s).toUInt64
    | .src => (v.pos (src s d.width i)).toUInt64 | .dst => (v.pos (dst s d.width i)).toUInt64
    | .src' => (v.pos (src s d.width (step s i))).toUInt64 | .dst' => (v.pos (dst s d.width (step s i))).toUInt64
    | .stride => (stride v s).toUInt64
    | .count => (left d.base i s).toUInt64 | .sub => (left d.base i s-1).toUInt64
   object b := (image k x b).storage
   policy := (ctx k x).policy
   memory _ := (ctx k x).mem
   saved := saved k x}
abbrev env (s : Phase) := World.structured (values (α:=α) s)
def scheme : Flow.Scheme (Input α) Mark (Payload Mark Bool) where
  world := env
  site := site
  target := target
  result := goal
  potential := potential

def view (x : Context α) (store : Value) (h src dst n st : UInt64) (slots : Slots) : Flow.Site Slots Memory :=
  ⟨23,#[none,none,slots[2]!,word x.d.v.cap.toUInt64,word src,word dst,word n,word st,some store,word h,
    slots[10]!,slots[11]!,slots[12]!,slots[13]!,slots[14]!,slots[15]!,slots[16]!],x.mem⟩
theorem render (k : Phase) (x : Input α k) (o : Bool) (h a b n : Mark) (st : Number Mark) (slots : Slots) :
    let e := env k x
    (Flow.Site.mk 23 (mid o h a b n st) 0).eval (e.withSaved slots) =
      view (ctx k x) (image k x o).storage (e.scalar h) (e.scalar a) (e.scalar b) (e.scalar n) (e.number st) slots := by
  simp only [Flow.Site.eval,mid,Env.slots,List.map_toArray,List.map_cons,List.map_nil]
  cases st <;> rfl

theorem present (t : Trip α s) :
    (scheme (α:=α)).invariant.state ⟨_,node t⟩ =
      view t.x t.image.storage t.finish.head.toUInt64 (t.v.pos t.source).toUInt64
        (t.v.pos t.target).toUInt64 t.count.toUInt64 t.speed.toUInt64 t.saved :=
  render _ (node t) false .moved .src .dst .count (.ref .stride) t.saved

abbrev Before (α : Type) [Resident α] (s : Side) (b : Bool) := Input α (.start (.travel s b))
abbrev old (s : Side) (b : Bool) := env (α:=α) (.start (.travel s b))
theorem going (x : Before α s b) : Going x.val.d s b := holds x.property
theorem position (x : Before α s b) : (old s b x).scalar (head s) = (destHead x.val.d s).toUInt64 := by cases s <;> rfl
theorem amount (x : Before α s b) : (old s b x).scalar (sizeKey s) = (count x.val.d s).toUInt64 := by
  cases s
  · rfl
  · rw [suffix x.val.valid]; rfl
theorem rate (x : Before α s b) : (old s b x).number (speed s) = (stride x.val.d.v s).toUInt64 := by cases s <;> rfl

end Drain.Close

end Vive.Core.Reference.Library.WordDeque
