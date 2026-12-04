-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.TaskPair.Typed.Sample

/-! Validate both tagged job results, both token releases and the final sum through the selected typed caller. Each class has a closed paired graph over the actual worker heads, including all retained caller frames. A conditional launch refusal follows its own recovery path. -/
namespace Vive.C.Sync.TaskPair.Typed

open Native (Recipe Keys notes)
open Joined (Side)
open Callback.Workers (Term)
open Core.Reference Interleaving
open Core.Reference.Library.Adapter (Payload Symbol Number)
open Source (Input Obj Field Frame Demand Head Cursor field demand demands Ref Actors)
open Runtime (State Installed driver)
open Segments (Clock span)
variable {p : Core.Checked} {c : Config} {z : Bool} {x : Sample z} {r : Ref p}

def total (c : Config) (z : Bool) := if z then Term.word (c.result 0) else c.expression z

def value (v : Option Term) := v.elim .vacant field
def reports (z : Bool) (v : Option Term) : Head p → Bool
  | .returned b slots => decide (b = v.isSome ∧ slots[0]? = some (field (param z)) ∧ slots[1]? = some (value v))
  | _ => false

abbrev Path (z : Bool) (t : Cursor p) (rs : List Recipe) := Segments.Path (env (z := z)) t (demands rs)
structure Answer (z : Bool) (t : Cursor p) (rs : List Recipe) (v : Option Term) where
  route : Path z t rs
  found : reports z v route.last

def path (z : Bool) (t : Cursor p) (rs : List Recipe) : Core.Result (Path z t rs) :=
  (Segments.path? (sourceReader z p) t (demands rs)).elim (.error "missing a typed token operation") .ok

def answer (z : Bool) (t : Cursor p) (rs : List Recipe) (v : Option Term) : Core.Result (Answer z t rs v) := do
  let route ← path z t rs
  if ok : reports z v route.last then return ⟨route,ok⟩
  throw "expected the original word and its corresponding result"

def payload : Term → Obj | .word n => .word (.lit n) | t => .word (.ref t)
def tagged (z : Bool) (item : Obj) : Field := .object (Payload.tuple [payload (tag z),item])
def leftTag (z : Bool) : Field := tagged z (Payload.tuple [payload (param z)])
def rightTag (c : Config) (z : Bool) : Field := tagged z (payload (c.sibling z))

structure Last (c : Config) (z : Bool) where
  left : Frame
  right : Frame
  first_ : left[2]? = some (leftTag z)
  second : right[2]? = some (rightTag c z)

def Last.team (last : Last c z) (p : Core.Checked) : Team (Head p) := ⟨.returned true last.left,.returned true last.right⟩

def final? (c : Config) (z : Bool) (v : Team (Head p)) : Option (Last c z) := do
  let ⟨.returned true a,.returned true b⟩ := v | none
  if ok : a[2]? = some (leftTag z) ∧ b[2]? = some (rightTag c z) then return ⟨a,b,ok.1,ok.2⟩
  none

structure PlanAt (r : Ref p) (c : Config) (z : Bool) where
  ungranted : r.body.decl.capabilities.entry.used = false
  vacant : VacantLocals r.body r.body.decl.locals.length
  failed : Answer z (cursor r z) Recipe.denial none
  opened : Path z (cursor r z) opening
  suspended : Cursor p
  gate : opened.last = .active suspended
  fork : Fork suspended
  declined : Answer z fork.refused retiring (some (param z))
  last : Last c z
  closure : (reader z p).Closure (last.team p) (start z (team z fork))
  joined : Answer z (fork.returns true true last.left last.right) retiring (some (total c z))

def check (r : Ref p) (c : Config) (z : Bool) : Core.Result (PlanAt r c z) := do
  unless r.body.decl.args.length == (parameters z).size do throw "expected a job input and a result slot"
  if ok : r.body.decl.capabilities.entry.used = false ∧ VacantLocals r.body r.body.decl.locals.length then
    let initial := cursor r z
    let failed ← answer z initial Recipe.denial none
    let opened ← path z initial opening
    match gate : opened.last with
    | .returned .. => throw "expected the conditional launch after cloning the token"
    | .active a =>
      let some f := Segments.fork? a | throw "expected a conditional fork with independent captures"
      let declined ← answer z f.refused retiring (some (param z))
      let fst := start z (team z f)
      let rd := reader z p
      let some result := rd.walk fst (Phase.choose z 0) | throw "expected the pair’s token operations"
      let some last := final? c z result.team | throw "expected the two tagged job outcomes"
      let some closure := rd.close? (last.team p) fst (Segments.size p) | throw "expected a closed pair of polling workers"
      let joined ← answer z (f.returns true true last.left last.right) retiring (some (total c z))
      return ⟨ok.1,ok.2,failed,opened,a,gate,f,declined,last,closure,joined⟩
  else throw "expected a caller with vacant locals and no protocol grants"

abbrev Plan (r : Ref p) (c : Config) := ∀ z, PlanAt r c z

def certify (r : Ref p) (c : Config) : Core.Result (Plan r c) := do
  let pos ← check r c false
  let neg ← check r c true
  return fun | false => pos | true => neg

end Vive.C.Sync.TaskPair.Typed
