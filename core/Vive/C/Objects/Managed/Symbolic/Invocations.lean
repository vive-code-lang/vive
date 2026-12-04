-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Managed.Symbolic.Context
import Vive.C.Objects.Managed.Symbolic.Arguments
import Vive.C.Objects.Managed.Symbolic.Scopes
import Vive.C.Objects.Managed.Worker

namespace Vive.C.Objects.Managed.Symbolic
open Service.Body
open Service.Body.Objects
open Vive.C.Storage (Types Location Data)

private def named : Scalar.Expr → Option Scalar.Place
  | .load (.outer p) => some p
  | _ => none

def pass (a : Active) : Actual → Option Passing
  | .reference i => (Actual.reference i).pass a
  | .read i => (Actual.read i).pass a
  | .value x => do wordArg a (← named x)
  | .projected t => do
    let ctx := localContext false a.frame
    let (v,_,trace) ← (ctx.val (Storage.evaluate ctx t)).run (a.world,{})
    guard (!trace.library && trace.history.all (!·.write))
    return .argument v

theorem pass_to (op : Actual) : Through (passing e) (pass a op) (op.pass (active e a)) := by
  cases op with
  | reference i =>
    apply Through.static
    intro _
    apply Through.returns
    rfl
  | read i =>
    apply Through.bind get_to
    intro _
    apply Through.returns
    rfl
  | value x =>
    intro v hit
    obtain ⟨p,hn,harg⟩ := Option.bind_eq_some.mp hit
    unfold named at hn
    split at hn
    · cases hn
      exact direct e harg
    · cases hn
  | projected t =>
    intro v hit
    obtain ⟨⟨x,w,r⟩,got,rest⟩ := Option.bind_eq_some.mp hit
    obtain ⟨_,ok,eqn⟩ := Option.bind_eq_some.mp rest
    cases eqn
    refine Option.bind_eq_some.mpr ⟨(x,fill e w,r),argument (e:=e) _ _ got,?_⟩
    exact Option.bind_eq_some.mpr ⟨_,ok,rfl⟩

def call (defs : Definitions) (a : Active) (c : Call) : Option Status := do
  let args ← c.args.mapM (pass a)
  let rows ← c.rows.pass a.frame
  let callee ← defs.bindArgs c.symbol a.world args rows none a.seen
  return .active {callee with callers := ⟨a.frame,c,a.seen⟩::a.callers}

theorem call_to : Through (status e) (call defs a c) (Service.Body.invoke defs (active e a) c) := by
  have args : Through (List.map (passing e)) (c.args.mapM (pass a)) (c.args.mapM (Actual.pass (active e a))) := by
    intro vals hit
    have m := Through.inputs (f:=passing e) (g:=id) (u:=pass a) (v:=Actual.pass (active e a)) c.args pass_to hit
    simpa using m
  simp only [call,Service.Body.invoke,Definitions.enter,bind_assoc]
  apply Through.bind args
  intro xs
  apply Through.static
  intro _
  apply Through.bind bound
  intro callee
  apply Through.returns
  rfl

def start (e : Env) (s : Worker.Start) := {s with active := active e s.active}

theorem enter (xs : List Datum) :
    Through (start e) (Worker.enter defs name xs) (Worker.enter defs name (xs.map (materialize e))) := by
  have supplied (loc : Vive.C.Storage.Location) : (xs.map (materialize e)).map Passing.value ++ [Passing.address loc] =
      (xs.map Passing.value ++ [Passing.address loc]).map (passing e) := by
    simp [Function.comp_def,passing]
  have world : fill e {cells:=#[none],life:=#[1]} = {cells:=#[none],life:=#[1]} := by simp [fill,cells]
  simp only [Worker.enter,supplied]
  apply Through.static
  intro fn
  apply Through.static
  intro out
  apply Through.static
  intro _
  apply Through.static
  intro loc
  have ready : Through (active e) _ _ := bound (e:=e) (defs:=defs) (name:=name) (w:={cells:=#[none],life:=#[1]})
    (args:=xs.map Passing.value ++ [Passing.address loc]) (rows:=none) (reserve:=none) (seen:={})
  rw [world] at ready
  apply Through.bind ready
  intro act
  apply Through.returns
  rfl

def before (a : Active) : Prefix → Option Active
  | .scope bindings id_ => Objects.scope a bindings id_
  | _ => none

theorem begin_ (ps : List Prefix) : Through (active e) (ps.foldlM before a) (ps.foldlM Prefix.run (active e a)) := by
  apply Through.foldl
  intro a t
  cases t <;> first | exact scope_to | exact Through.failed

end Vive.C.Objects.Managed.Symbolic
