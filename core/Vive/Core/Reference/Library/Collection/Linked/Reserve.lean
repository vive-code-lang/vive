-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Extend
import Vive.Core.Reference.Library.Collection.Linked.Image
import Vive.Core.Reference.Library.Collection.Allocation.Issue

/-! A reservation asks for a total slot count. It grows the link
    array before the entries. A denied second request retains
    the enlarged links and the complete logical list. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Reserve
open Adapter (Diagram)
open Code (links rows)
def width := arg "capacity"
def cap := capacity rows
def input := fill [Code.list,bits width]
structure Stage where
  ok : Bool
  image : Code.Image
  trace : List Action
def stage (yes : Bool) := Stage.mk yes Code.old []
def extend (n : Scalar) : Tree Stage :=
  let word_ := Demand.grow links (n+n)
  let slot_ := Demand.grow rows n
  let first := [Action.request word_ true]
  let table := {Code.old with ptr:=Issue.mark [] word_}
  let data := {table with data:=Issue.mark first slot_}
  .branch (.admit [] word_)
    (.branch (.admit first slot_)
      (.leaf ⟨true,data,first++[.request slot_ true]⟩)
      (.leaf ⟨false,table,first++[.request slot_ false]⟩))
    (.leaf ⟨false,Code.old,[.request word_ false]⟩)
def biggest (q x : Scalar) := Diagram.branch (Question.cmp .lt x q) (extend q) (extend x)
def maximum : Scalar := 9223372036854775807
def half : Scalar := 4611686018427387903
def grow (q : Scalar) := Diagram.branch (Question.cmp .le cap half)
  (.branch (.cmp .lt (cap+cap) 4) (biggest q 4) (biggest q (cap+cap))) (extend q)
def plan (q : Scalar) : Tree Stage :=
  .branch (.cmp .lt cap q) (.branch (.cmp .le q maximum) (grow q) (.leaf (stage false))) (.leaf (stage true))
def finish (d : Stage) := Outcome.mk d.ok (fill [d.image.pack,bits width]) d.trace
def reserve : Contract := ⟨input,(plan width).bind (fun d => .leaf (finish d))⟩

structure Request extends State where
  n : UInt64
  bound : arena.cap < 2^64
def Request.context (r : Request) := {r.toState.bind with arg:=r.n}
def Request.input (r : Request) := r.context.input
structure Outcome_ where
  ok : Bool
  state : State
def keep (r : Request) (success : Bool) := Outcome_.mk success r.toState
def target (r : Request) :=
  let c := r.arena.cap
  if c+c≤limit then max (max (c+c) 4) r.n.toNat else r.n.toNat
def pay (r : Request) (n : Nat) :=
  let a := r.arena
  let one := Reference.request r.policy r.mem (n*2-a.links.size)
  if one.1 then
    let two := Reference.request r.policy one.2 (n-a.cap)
    let out := a.grow (n*2) (if two.1 then n else 0)
    Outcome_.mk two.1 {r.toState with arena:=out,mem:=two.2}
  else Outcome_.mk false {r.toState with mem:=one.2}
def after (r : Request) :=
  if r.n.toNat≤r.arena.cap then keep r true
  else if r.n.toNat≤limit then pay r (target r) else keep r false
def frame (r : Request) (a : Arena) := #[some a.pack,word r.n]
def packet (r : Request) (o : Outcome_) : Adapter.Call :=
  ⟨frame r r.arena,r.mem,r.policy,0,o.ok,frame r o.state.arena,o.state.mem⟩
def spec (r : Request) := packet r (after r)
theorem target_large (r : Request) : r.n.toNat≤target r := by simp only [target]; split <;> omega
theorem target_bound (r : Request) (b : r.n.toNat≤limit) : target r≤limit := by simp only [target]; unfold limit at *; split <;> omega
theorem preserves (r : Request) (h : r.arena.Represents xs) : (after r).state.arena.Represents xs := by
  simp only [after,pay,keep]
  repeat' split
  all_goals first | exact h | exact h.grow _ _
theorem ensures (r : Request) (h : (after r).ok) : r.n.toNat≤(after r).state.arena.cap := by
  have large := target_large r
  unfold after at *
  split <;> rename_i g
  · simpa [keep]
  rw [if_neg g] at h
  split <;> rename_i b
  · rw [if_pos b] at h
    simp only [pay] at *
    split <;> simp_all
    omega
  · simp [b,keep] at h
theorem refused (r : Request) (h : (after r).ok=false) : (after r).state.arena.rows=r.arena.rows := by
  simp only [after,keep,pay] at h ⊢
  repeat' split
  all_goals first | rfl | simp_all [Arena.grow]
end Reserve
end Linked

end Vive.Core.Reference.Library.Collection
