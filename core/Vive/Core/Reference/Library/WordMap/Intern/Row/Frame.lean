-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Intern.Row.Phase

namespace Vive.Core.Reference.Library.WordMap.Intern.Row
open Adapter
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K]

inductive Mark where | mask | hash | pos | newMask | dest | count | length | resident
  deriving DecidableEq
inductive Part where | cells | query | key | reserved | written | rows | room | filled | item
  deriving DecidableEq
abbrev Data := Payload Mark Part
abbrev Slot := Symbol Mark Data
abbrev Frame := Structured Mark Part

def env (y : Run (K:=K) b) : Env Mark Part where
  scalar
    | .mask => mask y.x.t.width
    | .hash => KeyForm.hash y.x.key
    | .pos => (y.x.t.cursor y.x.key).toUInt64
    | .newMask => mask (y.x.write.final .copyOrInsert).width
    | .dest => (y.x.write.next.cursor y.x.key).toUInt64
    | .count => y.x.next
    | .length => y.x.rows.items.size.toUInt64
    | .resident => y.x.selected
  object
    | .cells => y.x.t.storage wordValue
    | .query => KeyForm.stored y.x.query
    | .key => KeyForm.stored y.x.key
    | .reserved => y.x.write.next.storage wordValue
    | .written => (y.x.write.final .copyOrInsert).storage wordValue
    | .rows => .buffer y.x.rows.cap y.x.rows.items
    | .room => .buffer y.x.room.cap y.x.rows.items
    | .filled => .buffer y.x.room.cap (y.x.rows.items.push y.x.rows.item)
    | .item => y.x.rows.item
  policy := y.x.rows.policy
  units := y.x.write.units
  memory
    | 0 => y.x.rows.mem
    | 1 => y.x.room.mem
    | 2 => y.x.write.allocation.mem
    | 3 => release (KeyForm.stored y.x.query) y.x.rows.mem
    | _ => y.x.after

abbrev world (b : Phase) := World.structured (env (K:=K) (b:=b))
def reg (k : Mark) : Slot := .word (.ref k)
def atom (v : Part) : Slot := .object (.atom v)
def owner (new_ : Bool) : Slot :=
  .object (.tuple [.atom (if new_ then .written else .cells),.word (.ref (if new_ then .newMask else .mask))])

def finalMem (b : Phase) := if b.ok && !b.reserve then 4 else if b.space then 2 else 1
def pattern (b : Phase) : Pattern Mark Data :=
  let id_ := reg (if b.hit then .resident else .count)
  let rows := atom (if b.reserve then if b.ok then .filled else .room else .rows)
  ⟨#[owner false,atom .query,atom .rows,atom .item,.vacant],b.ok,
    #[owner b.take,if b.ok then .vacant else atom .query,rows,if b.ok then .vacant else atom .item,
      if b.ok then id_ else .vacant],finalMem b⟩

private theorem retained (y : Run (K:=K) b) (hit : b.hit) : b.ok ∧ b.space ∧ !b.reserve := by
  cases b with
  | denied => contradiction
  | entered a s => cases s <;> first | contradiction | exact ⟨rfl,rfl,rfl⟩

theorem final (y : Run (K:=K) b) : (world b y).memory (finalMem b)=y.x.after := by
  unfold finalMem
  split
  · rfl
  · rename_i no
    have miss : y.x.write.found=false := by
      apply Bool.eq_false_iff.mpr
      intro yes; obtain ⟨ok,_,keep⟩ := retained y (y.hit.symm.trans yes)
      exact no (Bool.and_eq_true_iff.mpr ⟨ok,keep⟩)
    rw [Input.after,y.room,y.ok,y.reserve]
    cases space : b.space
    · rfl
    · simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,if_neg no,Write.Request.after,miss];rfl

theorem meaning (y : Run (K:=K) b) : (pattern b).eval (world b y)=y.x.spec := by
  let e := world b y
  have map : e.value (owner b.take)=some (y.x.table.owner wordValue) := by
    rw [y.table];cases b.take <;>rfl
  have id_ : e.value (reg (if b.hit then .resident else .count))=word y.x.selected := by
    cases h : b.hit
    · rw [y.id_ (by simp [h])];rfl
    · rfl
  have rows : e.value (atom (if b.reserve then if b.ok then .filled else .room else .rows))=
      some (.buffer y.x.room.cap y.x.items) := by
    rw [Input.items,y.reserve,y.ok]
    cases h : b.reserve
    · rw [y.prev (by simp [h])];rfl
    · cases b.ok <;> rfl
  unfold Pattern.eval Input.spec
  rw [show (pattern b).final=finalMem b from rfl,final,y.ok,Input.result,y.ok,←map,←rows,←id_]
  unfold pattern
  cases b.ok <;> rfl

end Vive.Core.Reference.Library.WordMap.Intern.Row
