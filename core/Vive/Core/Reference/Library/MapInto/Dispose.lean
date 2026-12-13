-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapInto.Reader
import Vive.Core.Reference.Library.Adapter.Flow.Reader

/-! Explicit consumption releases each unread key before its value.
    Empty drain recovery keeps the row at the same width. -/
namespace Vive.Core.Reference.Library.MapInto
open Adapter
def blank (n : Nat) := Value.record [.indexed 0 (Array.replicate n none),.word (n.toUInt64-1)]

namespace Cursor
def dispose (m : Memory) (v : MapScan.Pair) := Reference.release v.value (Reference.release v.key m)
def disposed (x : Cursor) := x.items.foldl dispose x.mem
def next (x : Cursor) := { x.after with mem := dispose x.mem x.pair }
def recovered (x : Cursor) := Value.record [x.t.row,.word (x.t.width.toUInt64-1)]

theorem step (x : Cursor) (h : x.hit.isSome) :
    x.next.t.width=x.t.width ∧ x.next.remaining+1=x.remaining ∧ x.next.disposed=x.disposed := by
  have xs : x.items=x.pair :: x.next.items := by
    have head : x.hit=some x.pair := by cases e:x.hit <;> simp_all [pair]
    have tail : (x.take h).items=x.next.items := by simp only [next,after,dif_pos h];rfl
    rw [x.suffix h,tail,head];rfl
  refine ⟨?_,by unfold MapScan.Request.remaining;rw [xs];rfl,?_⟩
  · simp only [next,after,dif_pos h]
    change (x.t.entries.setIfInBounds x.pos none).size=x.t.entries.size
    simp
  · unfold disposed;rw [xs];rfl

theorem done (x : Cursor) (miss : x.hit.isSome=false) :
    x.disposed=x.mem ∧ x.recovered=blank x.t.width := by
  have n : x.remaining=0 := by simpa [miss] using x.present.symm
  have zero := x.count.trans n
  have empty : x.items=[] := List.eq_nil_of_length_eq_zero n
  have stop : x.pos=x.t.width := by rcases x.first.1 with e|⟨_,_,h⟩ <;> simp_all
  have cleared : x.t.cells=Array.replicate x.t.width none := by
    apply Array.ext (by simp [MapScan.Table.cells,MapScan.Table.width])
    intro i left right
    have hole : x.t.item i=none := by
      by_cases h : i<x.start.toNat
      · exact x.cleared _ h
      · exact x.first.2 i (by omega) (by simpa [stop] using right)
    have at_ := x.t.at i
    rw [hole,Array.getElem?_eq_getElem left] at at_
    simpa using at_
  simp only [disposed,empty,List.foldl_nil,recovered,blank,MapScan.Table.row,zero,cleared,and_self]

theorem release_blank (n : Nat) (m : Memory) :
    Reference.release (blank n) m={m with held:=m.held-n} := by
  let f := fun (cell : Option Value) (m : Memory) => match _selected : cell with
    | none => m
    | some v => Reference.release v m
  have inert (i : Nat) (m : Memory) : (List.replicate i none).foldr f m=m := by
    induction i with
    | zero => rfl
    | succ i ih => rw [List.replicate_succ,List.foldr_cons,ih]
  simp only [blank,Reference.release,List.foldr_cons,List.foldr_nil]
  change (Array.replicate n none).foldr f _ = _
  rw [←Array.foldr_toList,Array.toList_replicate,inert,Array.size_replicate]
end Cursor
end Vive.Core.Reference.Library.MapInto

namespace Vive.Core.Reference.Library.MapInto.Close
open Adapter
inductive Mode where | discardIter | discardDrain | recover deriving DecidableEq
def Mode.next : Mode → Query | .discardIter => .next | _ => .wrappedNext
def Mode.held (x : Cursor) : Mode → Value | .discardIter => x.token | _ => x.wrapped
def Mode.locals : Mode → Nat | .discardDrain => 3 | _ => 2
def Mode.args (x : Cursor) : Mode → Slots
  | .recover => #[some x.wrapped,none]
  | mode => #[some (mode.held x)]
def Mode.out (w : Nat) : Mode → Slots | .recover => #[none,some (blank w)] | _ => #[none]
def Mode.final (w : Nat) (m : Memory) : Mode → Memory
  | .recover => m | _ => {m with held:=m.held-w}
def Mode.spec (k : Mode) (x : Cursor) : Call :=
  ⟨k.args x,x.mem,x.policy,x.remaining,true,k.out x.t.width,k.final x.t.width x.disposed⟩

inductive Item where | before | after | map | key | value deriving DecidableEq
abbrev Frame := Template Unit Item
def active (x : Cursor) := x.hit.isSome
abbrev Input b := Sample active b
def node (x : Cursor) : Sigma Input := ⟨active x,x,rfl⟩
def world (k : Mode) (b : Bool) (x : Input b) : Env Unit Item where
  scalar _ := 0
  object
    | .before => k.held x.val
    | .after => k.held x.val.next
    | .key => x.val.pair.key
    | .value => x.val.pair.value
    | .map => x.val.recovered
  policy := x.val.policy
  memory
    | 1 => Reference.release x.val.pair.key x.val.mem
    | 2 => x.val.next.mem
    | 3 => x.val.release
    | _ => x.val.mem
  units := 0
def start (k : Mode) (r : Item) : Frame :=
  if k=.discardIter then #[.object r,.vacant,.vacant] else #[.object r,.vacant,.vacant,.vacant]
def finish : Mode → Flow.End Frame Nat
  | .recover => ⟨true,#[.vacant,.object .map],0⟩
  | _ => ⟨true,#[.vacant],3⟩
def answer (k : Mode) (x : Cursor) : Flow.End Slots Memory :=
  ⟨true,k.out x.t.width,k.final x.t.width x.disposed⟩
def scheme (k : Mode) : Flow.Scheme Input Unit Item where
  world := world k
  site _ := ⟨0,start k .before,0⟩
  result _ x := answer k x.val
  potential _ x := x.val.remaining+1
  target b := if b then .more ⟨0,start k .after,2⟩ else .done (finish k)

theorem sound (k : Mode) : (scheme k).sound := by
  intro b sample
  let x := sample.val
  have h : x.hit.isSome=b := sample.property
  cases b
  · obtain ⟨m,e⟩ := x.done h
    refine ⟨?_,by change 0+1≤x.remaining+1;omega⟩
    change answer k x = _
    cases k
    · unfold answer;rw [m];rfl
    · unfold answer;rw [m];rfl
    · change answer .recover x=⟨true,#[none,some x.recovered],x.mem⟩
      unfold answer;rw [m,e];rfl
  · obtain ⟨w,l,m⟩ := x.step h
    have pol : x.next.policy=x.policy := by simp only [Cursor.next,Cursor.after,dif_pos h];rfl
    refine ⟨node x.next,pol,?_,?_,?_⟩
    · change answer k x.next=answer k x
      unfold answer;rw [w,m]
    · cases k <;> rfl
    · change 0+1+(x.next.remaining+1)≤x.remaining+1
      omega
end Vive.Core.Reference.Library.MapInto.Close
