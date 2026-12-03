-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Lookup
import Vive.Core.Reference.Library.Adapter.Flow.Reader

/-! A cursor retains the unvisited suffix and the link leading
    into it. A miss costs one comparison per resident and
    leaves the terminal link available for insertion. -/
namespace Vive.Core.Reference.Library.WordSet.Find

open Adapter
structure Cursor where
  r : Request
  ptr : Addr
  xs : List Nat
  sub : xs ⊆ r.nodes
  walk : Walk r.t.links ptr xs
  either : r.t.cap=0 ∨ ptr.backed r.t.cap
  saved : Slots
abbrev Cursor.t (x : Cursor) := x.r.t
def begin_ (r : Request) : Cursor :=
  ⟨r,r.root,r.nodes,fun _ h => h,r.valid.paths.walk _,by
    by_cases z : r.t.cap=0
    · exact .inl z
    · exact .inr (bucket_lt r.valid.fits (Nat.pos_of_ne_zero z) r.key),#[]⟩
def Cursor.at_ (x : Cursor) := (x.ptr.offset x.t.cap).toUInt64
def Cursor.fst (x : Cursor) := x.xs.head?.getD 0
def Cursor.item (x : Cursor) := x.t.get x.fst
def Cursor.tail (x : Cursor) := x.xs.tail
def Cursor.target (x : Cursor) := splitAt x.t x.r.key x.xs
def Cursor.goal (x : Cursor) := pred x.ptr x.target.before
def Cursor.position (x : Cursor) := (x.goal.offset x.t.cap).toUInt64
def Cursor.index (x : Cursor) := found x.target

variable {x : Cursor}
theorem Cursor.begins (h : x.xs ≠ []) : x.xs=x.fst::x.tail := by
  simp only [fst,tail]; cases e : x.xs <;> first | contradiction | rfl
theorem Cursor.resident (h : x.xs ≠ []) : x.fst∈x.r.nodes := x.sub (by rw [begins h]; exact .head _)
theorem Cursor.inside (h : x.xs ≠ []) : x.fst<x.t.cap := Nat.lt_of_lt_of_le (x.r.valid.index (resident h)) x.r.valid.extent
theorem Cursor.backed (h : x.xs ≠ []) : x.ptr.backed x.t.cap :=
  x.either.resolve_left (Nat.ne_of_gt (Nat.zero_lt_of_lt (inside h)))
def Cursor.next (x : Cursor) (h : x.xs ≠ []) (s : Slots) : Cursor :=
  ⟨x.r,.link x.fst,x.tail,fun _ m => x.sub (by rw [begins h]; exact .tail _ m),
   ((begins h) ▸ x.walk).next,.inr (inside h),s⟩
theorem Cursor.shift (h : x.xs ≠ []) (ne : x.item ≠ x.r.key) (s) :
    (x.next h s).goal=x.goal ∧ (x.next h s).index=x.index := by
  unfold item at ne
  have rest : x.target=(x.next h s).target.keep x.fst := by
    unfold target; rw [begins h,splitAt,if_neg ne]; rfl
  simp only [goal,index,rest]; exact ⟨rfl,rfl⟩
theorem Cursor.exact (h : x.xs ≠ []) (eq : x.item=x.r.key) : x.goal=x.ptr ∧ x.index=some x.fst := by
  unfold item at eq
  have k : x.target=⟨[],x.fst::x.tail⟩ := by unfold target; rw [begins h,splitAt,if_pos eq]
  simp only [goal,index,k]; exact ⟨rfl,rfl⟩

def args (r : Request) (p i w : Option Value) :=
  #[some (.reference r.t.row.storage),some (.reference r.t.dir.owner),word (mask r.t.cap),
    some (.reference (.word r.key)),word (hash r.key),p,i,w]
def argIndex (idx : Option Nat) := idx.map (Value.word ∘ Nat.toUInt64)
def loan (r : Request) (idx : Option Nat) := idx.map fun i => Value.reference (.word (r.t.get i))
def answer (x : Cursor) : Flow.End Slots Memory :=
  ⟨x.index.isSome,args x.r (word x.position) (argIndex x.index) (loan x.r x.index),x.r.mem⟩
def spec (r : Request) : Call :=
  ⟨args r none none none,r.mem,r.policy,r.t.top,(answer (begin_ r)).ok,(answer (begin_ r)).out,r.mem⟩
theorem done (h : x.xs=[]) :
    answer x=⟨false,args x.r (word x.at_) none none,x.r.mem⟩ := by
  simp only [answer,Cursor.position,Cursor.goal,Cursor.index,Cursor.target,h]; rfl
theorem found_ (h : x.xs ≠ []) (eq : x.item=x.r.key) :
    answer x=⟨true,args x.r (word x.at_) (word x.fst.toUInt64) (some (.reference (.word x.item))),x.r.mem⟩ := by
  simp only [answer,Cursor.position,(Cursor.exact h eq).1,(Cursor.exact h eq).2]; rfl
theorem next_ (h : x.xs ≠ []) (ne : x.item ≠ x.r.key) (s) : answer (x.next h s)=answer x := by
  simp only [answer,Cursor.position,(Cursor.shift h ne s).1,(Cursor.shift h ne s).2]; rfl

end Vive.Core.Reference.Library.WordSet.Find
