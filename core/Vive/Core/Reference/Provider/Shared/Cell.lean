-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Observation

/-! Logical custody of the descriptor handed across a shared-cell ABI.
    The lock implementation may keep a stale bitwise copy while held.
    It has no permission to issue that copy. -/
namespace Vive.Core.Reference.Provider.Shared

inductive Role where
  | create | acquire | release | close
  deriving Repr, DecidableEq

def Role.sends : Role → Bool
  | .create | .release => true
  | _ => false

inductive Cell where
  | closed
  | ready (elem : Ty) (buffer : Value)
  | held (elem : Ty)

def Cell.contents : Cell → List (Ty × Value)
  | .ready ty v => [(ty,v)]
  | _ => []

/-- A permitted successful transition. The incoming descriptor can be
    different after an edit. Receipt of a descriptor always reads the
    exact current resident, with its original type. -/
def takeStep (ty : Ty) : Role → Cell → Option Value → Option (Cell × Option Value)
  | .create, .closed, some v => some (.ready ty v, none)
  | .acquire, .ready t v, none => if t == ty then some (.held ty, some v) else none
  | .release, .held t, some v => if t == ty then some (.ready ty v, none) else none
  | .close, .ready t v, none => if t == ty then some (.closed, some v) else none
  | _, _, _ => none

theorem held_excludes (ty t : Ty) (value : Option Value) :
    takeStep ty .acquire (.held t) value = none ∧
    takeStep ty .close (.held t) value = none := ⟨rfl,rfl⟩

abbrev Bank := UInt64 → Cell

def install (b : Bank) (key : UInt64) (cell : Cell) : Bank :=
  fun other => if key = other then cell else b other

structure Posting where
  key : UInt64
  role : Role
  element : Ty
  sent : Option Value
  received : Option Value

def Posting.sentAt (q : Posting) (key : UInt64) : List (Ty × Value) :=
  if q.key = key then (q.sent.map (q.element,·)).toList else []

def Posting.receivedAt (q : Posting) (key : UInt64) : List (Ty × Value) :=
  if q.key = key then (q.received.map (q.element,·)).toList else []

def Posting.moves (q : Posting) (before after : Bank) :=
  ∃ cell, takeStep q.element q.role (before q.key) q.sent = some (cell,q.received) ∧
    after = install before q.key cell

theorem Posting.balanced {q : Posting} (moved : q.moves b c) (key : UInt64) :
    (b key).contents ++ q.sentAt key = q.receivedAt key ++ (c key).contents := by
  obtain ⟨next,step,rfl⟩ := moved
  unfold install sentAt receivedAt
  by_cases hit : q.key = key
  rotate_left
  · simp [hit]
  subst key
  obtain ⟨k,role,ty,sent,received⟩ := q
  simp only [↓reduceIte] at *
  unfold takeStep at step
  split at step <;> try contradiction
  all_goals try (split at step <;> try contradiction)
  all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj step)
  all_goals simp_all [Cell.contents]

end Vive.Core.Reference.Provider.Shared
