-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Edit.Model

namespace Vive.Core.Reference.Library.WordVector.Edit
open Collection.Dense.Edit Adapter
inductive Mark where | first | second | last | len | old deriving DecidableEq
inductive State where | original | updated | swapped | old deriving DecidableEq
abbrev Cell := Payload Mark State
abbrev Slot := Symbol Mark Cell
abbrev Frame := Structured Mark State
abbrev Input (q : Operation) (k : Output) (s : Bool) := Sample (fun r : q.Input k => q.ok r.toRequest) s

def reg (w : Mark) : Slot := .word (.ref w)
def obj (x : State) : Slot := .object (.atom x)
def picked (k : Output) : Cell := if k.scalar then .word (.ref .old) else .atom .old

def values (q : Operation) (r : Request) : Env Mark State where
  scalar
    | .first => r.first | .second => r.second | .last => r.last.toUInt64 | .len => r.n.toUInt64
    | .old => match q.observed r with | .word n => n | _ => 0
  object
    | .original => .buffer r.cap r.items
    | .updated => .buffer r.cap (q.update r)
    | .swapped => .buffer r.cap (Operation.swapped r)
    | .old => q.observed r
  policy := r.policy
  memory i := if i=0 then r.mem else q.memory r
  units := 0

def env (x : Input q k s) := (values q x.val.toRequest).structured
theorem observed (x : q.Input k) : (picked k).value (values q x.toRequest) = q.observed x.toRequest := by
  unfold picked
  split
  · rename_i h
    obtain ⟨n,got⟩ := x.scalar h
    simp only [Payload.value,Env.number,values,got]
  · rfl

def pattern (q : Operation) (k : Output) (ok : Bool) : Pattern Mark Cell :=
  let ports owner := q.ports owner (reg .first) (reg .second)
  let retained := if q=.release then .vacant else if ok then obj .updated else obj .original
  let item := if q.displaces then picked k else .word (.lit 0)
  let src := ports (obj .original)
  let out := ports retained
  let m := if q=.release then 1 else 0
  match k with
  | .direct _ =>
    ⟨q.withResult src .vacant,ok,q.withResult out (if ok then item.symbol else .vacant),m⟩
  | .tagged form =>
    ⟨replyArgs form.format src .vacant,true,response form.format out ok item,m⟩

theorem meaning (q : Operation) (k : Output) (ok : Bool) (x : Input q k ok) :
    (pattern q k ok).eval (env x) = q.spec k x.val := by
  have port (a : Slot) : (env x).slots (q.ports a (reg .first) (reg .second)) =
      q.ports ((env x).value a) (word x.val.first) (word x.val.second) := by cases q <;> rfl
  have item : (if q.displaces then picked k else .word (.lit 0)).value (values q x.val.toRequest) =
      q.observed x.val.toRequest := by
    cases q <;> first | rfl | exact observed x.val
  have status : q.ok x.val.toRequest = ok := x.property
  have put (s : Frame) (v : Slot) : (env x).slots (q.withResult s v) =
      q.withResult ((env x).slots s) ((env x).value v) := by
    unfold Operation.withResult
    split <;> simp [Env.slots]
  simp only [env] at port put
  cases k with
  | tagged form =>
    simp only [Operation.spec,Operation.retained,status,pattern,Pattern.eval,env,argsEval,replyEval,item]
    rw [port,port]
    cases q <;> cases ok <;> rfl
  | direct words =>
    simp only [Operation.spec,Operation.retained,status,pattern,Pattern.eval,env,put,port]
    cases ok <;> simp only [Bool.false_eq_true,↓reduceIte,Payload.render,item]
    all_goals cases q <;> rfl

end Vive.Core.Reference.Library.WordVector.Edit
