-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Path
import Vive.Core.Reference.Library.Adapter.Flow.Reader

/-! A checked directory supplies the chain reached by a query. Search
    compares its residents in order, retaining the link before the
    first matching key or the terminal zero link on a miss. -/
namespace Vive.Core.Reference.Library.SetProbe
open Adapter
open WordSet (Directory Addr mask start Walk pred found Cut)

structure Keys (α : Type) where
  value : α → Value
  same : α → α → Bool
  hash : α → UInt64
  work : α → Nat

def Keys.home (k : Keys α) (cap : Nat) (query : α) := (k.hash query &&& mask cap).toNat

structure Query (k : Keys α) where
  dir : Directory
  fits : dir.cap≤WordSet.limit
  count : Nat
  cells : Array (Option Value)
  key : α
  get : Nat → α
  nodes : List Nat
  walk : Walk dir.links (start (k.home dir.cap key)) nodes
  slot : ∀ i∈nodes, i<dir.cap ∧ cells[i]?.join=some (k.value (get i))
  mem : Memory
  policy : RunPolicy

variable {k : Keys α}
abbrev Query.cap (r : Query k) := r.dir.cap
def Query.row (r : Query k) := Value.indexed r.count r.cells
def Query.root (r : Query k) := start (k.home r.cap r.key)
def Query.accept (r : Query k) (i : Nat) := k.same (r.get i) r.key
def Query.cut (r : Query k) := Cut.split r.accept r.nodes
def Query.work (r : Query k) := k.work r.key+(1+k.work r.key)*r.cut.before.length

structure Cursor (k : Keys α) where
  r : Query k
  ptr : Addr
  xs : List Nat
  sub : xs ⊆ r.nodes
  walk : Walk r.dir.links ptr xs
  either : r.cap=0 ∨ ptr.backed r.cap
  saved : Slots

def begin_ (r : Query k) : Cursor k :=
  ⟨r,r.root,r.nodes,fun _ h => h,r.walk,by
    by_cases z : r.cap=0
    · exact .inl z
    · have nz : 0<WordSet.dirs r.cap := by unfold WordSet.dirs;omega
      exact .inr (Digest.bucket_lt _ (WordSet.dir_fit r.fits) nz),#[]⟩
def Cursor.at_ (x : Cursor k) := (x.ptr.offset x.r.cap).toUInt64
def Cursor.fst (x : Cursor k) := x.xs.head?.getD 0
def Cursor.item (x : Cursor k) := x.r.get x.fst
def Cursor.tail (x : Cursor k) := x.xs.tail
def Cursor.target (x : Cursor k) := Cut.split x.r.accept x.xs
def Cursor.goal (x : Cursor k) := pred x.ptr x.target.before
def Cursor.position (x : Cursor k) := (x.goal.offset x.r.cap).toUInt64
def Cursor.index (x : Cursor k) := found x.target
def Cursor.work (x : Cursor k) := (1+k.work x.r.key)*(x.target.before.length+1)

variable {x : Cursor k}
theorem Cursor.begins (h : x.xs ≠ []) : x.xs=x.fst::x.tail := by
  simp only [fst,tail]; cases e : x.xs <;> first | contradiction | rfl
theorem Cursor.resident (h : x.xs ≠ []) : x.fst∈x.r.nodes := x.sub (by rw [begins h]; exact .head _)
theorem Cursor.inside (h : x.xs ≠ []) : x.fst<x.r.cap := (x.r.slot _ (resident h)).1
theorem Cursor.backed (h : x.xs ≠ []) : x.ptr.backed x.r.cap :=
  x.either.resolve_left (Nat.ne_of_gt (Nat.zero_lt_of_lt (inside h)))
def Cursor.next (x : Cursor k) (h : x.xs ≠ []) (s : Slots) : Cursor k :=
  ⟨x.r,.link x.fst,x.tail,fun _ m => x.sub (by rw [begins h]; exact .tail _ m),
   ((begins h) ▸ x.walk).next,.inr (inside h),s⟩
theorem Cursor.shift (h : x.xs ≠ []) (ne : x.r.accept x.fst=false) (s) :
    x.target=(x.next h s).target.keep x.fst := by
  unfold target;rw [begins h,Cut.split,ne];rfl
theorem Cursor.exact (h : x.xs ≠ []) (eq : x.r.accept x.fst) : x.goal=x.ptr ∧ x.index=some x.fst := by
  have hit : x.target=⟨[],x.fst::x.tail⟩ := by unfold target;rw [begins h,Cut.split,if_pos eq]
  simp only [goal,index,hit];exact ⟨rfl,rfl⟩

def args (r : Query k) (p i w : Option Value) :=
  #[some (.reference r.row),some (.reference r.dir.owner),word (mask r.cap),
    some (.reference (k.value r.key)),word (k.hash r.key),p,i,w]
def argIndex (idx : Option Nat) := idx.map (Value.word ∘ Nat.toUInt64)
def loan (r : Query k) (idx : Option Nat) := idx.map fun i => Value.reference (k.value (r.get i))
def answer (x : Cursor k) : Flow.End Slots Memory :=
  ⟨x.index.isSome,args x.r (word x.position) (argIndex x.index) (loan x.r x.index),x.r.mem⟩
def spec (r : Query k) : Call :=
  ⟨args r none none none,r.mem,r.policy,r.work,(answer (begin_ r)).ok,(answer (begin_ r)).out,r.mem⟩
theorem done (h : x.xs=[]) :
    answer x=⟨false,args x.r (word x.at_) none none,x.r.mem⟩ := by
  simp only [answer,Cursor.position,Cursor.goal,Cursor.index,Cursor.target,h];rfl
theorem found_ (h : x.xs ≠ []) (eq : x.r.accept x.fst) :
    answer x=⟨true,args x.r (word x.at_) (word x.fst.toUInt64) (some (.reference (k.value x.item))),x.r.mem⟩ := by
  simp only [answer,Cursor.position,(Cursor.exact h eq).1,(Cursor.exact h eq).2];rfl
theorem next_ (h : x.xs ≠ []) (ne : x.r.accept x.fst=false) (s) : answer (x.next h s)=answer x := by
  simp only [answer,Cursor.position,Cursor.goal,Cursor.index,Cursor.shift h ne s];rfl

end Vive.Core.Reference.Library.SetProbe
