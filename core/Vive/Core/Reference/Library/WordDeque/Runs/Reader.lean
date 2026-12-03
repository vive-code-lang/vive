-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Runs.Model
import Vive.Core.Reference.Library.WordDeque.Metrics
import Vive.Core.Reference.Library.WordDeque.Arithmetic

/-! Read the selected constructor and the observers of either run. The
    logical index is used to relate a physical borrow to the sequence. -/
namespace Vive.Core.Reference.Library.WordDeque

namespace Runs
open Adapter
inductive Mark where | len | cap | head | space | low | first | count | index | pos | item
  deriving DecidableEq
abbrev Part := Payload Mark Unit
abbrev Slot := Symbol Mark Part
abbrev Frame := Structured Mark Unit
private def reg (i : Mark) : Slot := .word (.ref i)
private def val (i : Mark) : Part := .word (.ref i)
private def root : Slot := .object (.ref (.tuple [.atom (),val .head]))
private def part (a b : Part) : Slot := .object (.tuple [a,b])
private def token := part (val .first) (val .count)
private def loan : Slot := .object (.ref (val .item))
private def values (r : Request) (w : Run) : Env Mark Unit where
  scalar
    | .len => r.deq.len.toUInt64 | .cap => r.deq.cap.toUInt64 | .head => r.deq.head.toUInt64
    | .space => (space r.deq).toUInt64 | .low => (low r.deq).toUInt64
    | .first => w.first.toUInt64 | .count => w.count.toUInt64 | .index => r.a
    | .pos => (w.first+r.a.toNat).toUInt64 | .item => r.deq.get (w.base+r.a.toNat)
  object _ := r.deq.image.storage
  policy := r.policy
  memory _ := r.mem

namespace Open
private def short (r : Request) := decide (r.deq.len < space r.deq)
private abbrev Given := Sample short
private def refs (x : Given b) := values x.val (first x.val.deq)
private def size (b : Bool) := if b then Mark.len else Mark.space
private theorem equal (x : Given b) :
    high x.val.deq = if b then x.val.deq.len else space x.val.deq := by
  unfold high
  cases b
  · exact Nat.min_eq_right (Nat.le_of_not_gt (of_decide_eq_false x.property))
  · exact Nat.min_eq_left (Nat.le_of_lt (of_decide_eq_true x.property))
private def measures : Image.Metrics (refs (b:=b)) () :=
  ⟨fun x => x.val.deq.image,.ref .len,.ref .cap,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
private theorem subtract (x : Given b) :
    x.val.deq.len.toUInt64 - (refs x).scalar (size b) = (low x.val.deq).toUInt64 := by
  have le := Nat.min_le_left x.val.deq.len (space x.val.deq)
  have eq : (refs x).scalar (size b) = (high x.val.deq).toUInt64 := by rw [equal x]; cases b <;> rfl
  rw [eq]; exact word_sub le
private def reader (p : Checked) (b : Bool) : Reader (World.structured (refs (b:=b))) p where
  primitive op f m := measures.effect? op f m <|> structured? refs op f m
  compare op a c := match op,a,c with
    | .lt,.ref .len,.ref .space => some ⟨b,fun x =>
        (cmp_lt x.val.valid.length (Nat.lt_of_le_of_lt (Nat.sub_le ..) x.val.valid.word)).trans x.property⟩
    | _,_,_ => none
  calculate op a c := match op,a,c with
    | .sub,.ref .cap,.ref .head => some ⟨.ref .space,fun x => by
        apply word_sub
        rcases x.val.valid.head with e|⟨e,_⟩ <;> omega⟩
    | .sub,.ref .len,.ref n => if h : n=size b then some ⟨.ref .low,fun x => by subst n; exact subtract x⟩ else none
    | _,_,_ => none

def paths (p : Checked) : Cases spec Bool Mark Part p where
  all := [false,true]
  covers := by intro b; cases b <;> decide
  classify := short
  world _ := World.structured refs
  pattern b := ⟨#[root,.vacant,.vacant],true,#[root,part (val .head) (val (size b)),part (.word (.lit 0)) (val .low)],0⟩
  meaning b x := by
    unfold spec
    simp only [first,second,Run.token,equal x]
    cases b <;> rfl
  reader := reader p
end Open

namespace Read
private abbrev Given := Sample Input.validIndex
private def refs (x : Given b) := values x.val.toRequest x.val.w
private abbrev env (b : Bool) := World.structured (refs (b:=b))
private def measures : Image.Metrics (refs (b:=b)) () :=
  ⟨fun x => x.val.deq.image,.ref .len,.ref .cap,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

private theorem borrow (x : Given true) (f : Frame) (h : Image.located f s ()) (idx : f.number? a=some (.ref .pos)) :
    runOp policy ((env true x).slots f) m (.borrowCell dst s a) = .ok ⟨true,(env true x).slots (f.set! dst loan),m⟩ := by
  have off : readArg ((env true x).slots f) a = .ok (x.val.w.first+x.val.a.toNat).toUInt64 := (env true x).arg idx
  rw [←x.val.inside.contiguous _ (of_decide_eq_true x.property)] at off
  rw [x.val.valid.borrow (Input.within x.property) (measures.holds x h) off,Env.put]; rfl

private def effect (b : Bool) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (env b) op f m) :=
  match b,op with
  | true,.borrowCell dst s a =>
    if h : Image.located f s () ∧ f.number? a=some (.ref .pos) then
      some ⟨true,f.set! dst loan,m,fun x => borrow x f h.1 h.2⟩ else none
  | _,_ => none

private def reader (p : Checked) (b : Bool) : Reader (env b) p where
  primitive op f m := effect b op f m <|> structured? refs op f m
  compare op a c := match op,a,c with
    | .lt,.ref .index,.ref .count => some ⟨b,fun x => by
        have bound := x.val.inside.logical
        have size := x.val.valid.length
        have cmp := cmp_lt x.val.a.toNat_lt (show x.val.w.count < 2^64 by omega)
        change IR.Cmp.lt.eval x.val.a x.val.w.count.toUInt64=b
        simpa using cmp.trans x.property⟩
    | _,_,_ => none
  calculate op a c := match op,a,c with
    | .add,.ref .first,.ref .index => some ⟨.ref .pos,fun x => by
        change x.val.w.first.toUInt64 + x.val.a = (x.val.w.first+x.val.a.toNat).toUInt64; simp⟩
    | _,_,_ => none

def paths (p : Checked) : Cases Input.get Bool Mark Part p where
  all := [false,true]
  covers := by intro b; cases b <;> decide
  classify := Input.validIndex
  world := env
  pattern b := ⟨#[root,token,reg .index,.vacant],b,#[root,token,reg .index,if b then loan else .vacant],0⟩
  meaning b x := by unfold Input.get; rw [Input.exact,x.property]; cases b <;> rfl
  reader := reader p

def lengths (p : Checked) : Cases Input.length Bool Mark Part p where
  all := [false,true]
  covers := by intro b; cases b <;> decide
  classify := Input.validIndex
  world := env
  pattern _ := ⟨#[root,token,.vacant],true,#[root,token,reg .count],0⟩
  meaning _ _ := rfl
  reader := reader p
end Read
end Runs

end Vive.Core.Reference.Library.WordDeque
