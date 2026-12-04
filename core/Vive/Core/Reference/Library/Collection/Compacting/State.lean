-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Compacting.Plan
import Vive.Core.Reference.Library.Collection.Laws.Iterator

/-! A scan partitions the allocation into its retained prefix,
    selected unread interval and later suffix. An open visit
    has a vacancy where the caller can put one resident. -/
namespace Vive.Core.Reference.Library.Collection

namespace Compacting

structure Scan where
  cap : Nat
  kept : List Value
  holes : Nat
  unread : List Value
  suffix : List Value
  small : unread.length < 2^64
  policy : RunPolicy
  mem : Memory
namespace Scan
variable (s : Scan)
abbrev left := s.unread.length
def remaining := s.unread++s.suffix
def contents := s.kept++s.remaining
def cursor := Core.Compaction.mk s.kept.toArray s.holes s.remaining
def size := s.remaining.length
def value := Value.compact s.cap s.cursor
def token := Value.record [s.value,.word s.left.toUInt64]
def vector := Value.buffer s.cap s.contents.toArray
def tagged (clone : Bool) (seed : Value) := if clone then Value.record [s.token,seed] else s.token
def current := s.unread.head?
def drop : Scan := {s with unread:=s.unread.tail,holes:=s.holes+1,small:=by have := s.small; simp; omega}
def put (x : Value) := {s with kept:=s.kept++[x],holes:=s.holes-1}
def process (x : Option Value) := x.elim s.drop (s.drop.put ·)
def storage : (f : Form) → Store f | .compact => (s.cap,s.cursor) | f => Store.blank f
def env (seed item : Value) : Input where
  store k := s.storage k.kind
  scalar _ := s.left.toUInt64
  object k := if k="item" then item else seed
  policy := s.policy
  mem := s.mem
theorem contents_cursor : s.cursor.contents=s.contents := by simp [cursor,Core.Compaction.contents,contents]
theorem closing : Value.buffer s.cap s.cursor.finish=s.vector := by rw [Core.Compaction.finish,contents_cursor]; rfl
theorem cost : s.cursor.pending.size=s.size := by simp [size,cursor]
theorem remove (e : s.current=some old) : s.cursor.next=some (old,s.drop.cursor) := by
  cases h : s.unread
  · simp [current,h] at e
  · rename_i x xs
    simp [current,h] at e; subst x
    simp [cursor,remaining,h,drop]
theorem retained (v : s.holes>0) (x : Value) : s.cursor.keep x=some (s.put x).cursor := by
  have nz : s.holes≠0 := by omega
  simp [Core.Compaction.keep,cursor,put,nz,remaining]
theorem live (h : s.current=some x) : 0<s.left := by
  cases e : s.unread <;> simp_all [left,current]
theorem empty (h : s.current=none) : s.left=0 := by simpa [left,current] using h
theorem before (v : s.current=some x) : s.drop.left+1=s.left := by
  have := s.live v; simp [drop,left] at *; omega
end Scan

structure Task where
  scan : Scan
  seed : Value := .word 0
  item : Value := .word 0
namespace Task
variable (r : Task)
def env := r.scan.env r.seed r.item
def token (clone : Bool) := r.scan.tagged clone r.seed
def call (args : Slots) (out : Option Slots) (n : Nat := 0) : Adapter.Call :=
  ⟨args,r.scan.mem,r.scan.policy,n,out.isSome,out.getD args,r.scan.mem⟩
def visit (clone : Bool) := r.call #[some (r.token clone),none,none] <|
  if clone && r.scan.left≤1 then none else r.scan.current.map (fun old => #[none,some (r.scan.drop.tagged clone r.seed),some old])
def put (clone : Bool) := r.call #[some (r.token clone),some r.item,none]
  (if r.scan.holes=0 then none else some #[none,none,some ((r.scan.put r.item).tagged clone r.seed)])
def skip := r.call #[some r.scan.token,none] (some #[none,some r.scan.token])
def keep := r.call #[some r.scan.token] <| r.scan.current.map fun x => #[some ((r.scan.drop.put x).token)]
def remove := r.call #[some r.scan.token,none] <| r.scan.current.map fun old => #[some r.scan.drop.token,some old]
def replace := r.call #[some r.scan.token,some r.item] <| r.scan.current.map fun old => #[some ((r.scan.drop.put r.item).token),some old]
def close (clone : Bool) :=
  let before := if clone then #[some (r.token true),none,none] else #[some r.scan.token,none]
  let out := if clone then #[none,some r.scan.vector,some r.seed] else #[none,some r.scan.vector]
  r.call before (some out) r.scan.size
def last :=
  let args := #[some (r.token true),none,none]
  if r.scan.left>1 then r.call args none
  else match r.scan.current with
    | none => r.call args (some #[none,some r.scan.vector,some r.seed]) r.scan.size
    | some old =>
      let v := r.scan.drop.put r.seed
      r.call args (some #[none,some v.vector,some old]) v.size
end Task
end Compacting

end Vive.Core.Reference.Library.Collection
