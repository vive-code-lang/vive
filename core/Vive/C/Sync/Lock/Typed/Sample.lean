-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Flow
import Vive.Core.Reference.Interleaving.Segments.Script
import Vive.Core.Reference.Library.Adapter.Structure
import Vive.Core.Reference.Library.SharedCell.Reader

/-! Interpret typed source slots for a shared word edit. The nominal context and carrier can be packed and unpacked by the ordinary library reader. Numeric expressions retain the same word terms as the emitted C; the single less-than decision is known for the chosen comparison class. -/
namespace Vive.C.Sync.Lock.Typed

open Core.Reference
open Core.Reference.Library.Adapter (Symbol Number Payload Fields Template)
open Callback.Workers (Term)
open Core.Reference.Interleaving
abbrev Obj := Payload Term (Option Term)
abbrev Field := Symbol Term Obj
abbrev Frame := Template Term Obj
abbrev Head (p : Core.Checked) := Segments.Head p Term Obj
abbrev Cursor (p : Core.Checked) := Segments.Cursor p Term Obj

structure Sample (c : Config) (tag : Bool) where
  n : UInt64
  ids : Keys
  flag : c.compare n = tag
  policy : Core.RunPolicy
  mem : Memory

variable {c : Config} {b : Bool} (x : Sample c b)

def Sample.eval := (Lock.env x.n x.ids).eval
def Sample.withMem (mem : Memory) := {x with mem}
def content (v : Option UInt64) := match v with
  | none => Core.Reference.Library.SharedCell.empty
  | some w => Core.Reference.Library.SharedCell.full (.word w)

def base : Core.Reference.Library.Adapter.Env Term (Option Term) :=
  ⟨x.eval, fun a => content (a.map x.eval),x.policy,fun _ => x.mem,0,#[]⟩

def env := (base x).structured

def term : Number Term → Term | .lit v => .word v | .ref v => v
def field : Term → Field | .word w => .word (.lit w) | t => .word (.ref t)
def item (v : Option Term) : Field := .object (.atom v)

@[simp] theorem number (a : Number Term) : (env x).number a = x.eval (term a) := by cases a <;> rfl
@[simp] theorem word (t : Term) : (env x).value (field t) = some (.word (x.eval t)) := by cases t <;> rfl
@[simp] theorem buffer (v : Option Term) : (env x).value (item v) = some (content (v.map x.eval)) := rfl

mutual
  private theorem sameVal (v : Obj) : v.value (base (x.withMem m)) = v.value (base x) := by
    cases v with
    | word w => cases w <;> rfl
    | atom _ => rfl
    | ref p => simp [Payload.value,sameVal p]
    | record f => simp [Payload.value,sameFields f]

  private theorem sameFields (f : Fields Term (Option Term)) : f.values (base (x.withMem m)) = f.values (base x) := by
    cases f with
    | nil => rfl
    | cons v rest => simp [Fields.values,sameVal v,sameFields rest]
end

private theorem sameField (v : Field) : (env (x.withMem m)).value v = (env x).value v := by
  cases v with
  | vacant | saved => rfl
  | word w => cases w <;> rfl
  | object obj => exact congrArg some (sameVal x obj)

@[simp] theorem cells (s : Frame) : (env (x.withMem m)).slots s = (env x).slots s := by
  unfold Core.Reference.Library.Adapter.Env.slots; rw [show (env (x.withMem m)).value = (env x).value from funext (sameField x)]

private theorem saved (s : Segments.Saved p Term Obj) : s.frame (env (x.withMem m)) = s.frame (env x) := by
  simp [Segments.Saved.frame,Segments.Point.frame]

theorem retained {cur : Cursor p} (at_ : cur.at (env x) a) (mem : Memory) : cur.at (env (x.withMem mem)) a := by
  obtain ⟨banks,s,staged,rfl⟩ := at_
  refine ⟨banks,s,staged,?_⟩
  simp [Segments.Cursor.actual,Segments.Point.frame,saved]

@[noinline] def reader (c : Config) (tag : Bool) (p : Core.Checked) : Core.Reference.Library.Adapter.Reader (env (c := c) (b := tag)) p where
  primitive := Core.Reference.Library.Adapter.structured? base
  compare := fun op a b => match op with
    | .lt => if h : term a = param ∧ term b = .word c.limit then
        some ⟨tag,fun v => by rw [number,number,h.1,h.2]; exact v.flag⟩
      else none
    | _ => none
  calculate := fun op a b => match op with
    | .add => some ⟨.ref (.plus (term a) (term b)),fun _ => by rw [number,number]; rfl⟩
    | _ => none

end Vive.C.Sync.Lock.Typed
