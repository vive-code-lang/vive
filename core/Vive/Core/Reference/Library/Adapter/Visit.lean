-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Cases

/-! A step consumes the cursor on a hit and returns it on a miss.
    Check both caller exits, using the selected loop for the step. -/
namespace Vive.Core.Reference.Library.Adapter

/-- Accept the loop itself or a caller that forwards its arguments,
    status, outputs and memory unchanged on every exit. -/
def Cases.forward? [DecidableEq W] [DecidableEq V] (c : Cases spec K W V p)
    (read : ∀ q, Option (Implementation spec p q)) (q : CheckedProc) : Option (Implementation spec p q) :=
  let worker (b : K) : Summarize (c.world b) p := fun q f m => do
    let t := c.pattern b
    if h : f=t.args ∧ m=0 then
      let d ← read q
      return ⟨t.ok,t.out,t.final,d.cost,false,fun x => by
        have r := d.executes x.val
        rw [←c.meaning b x] at r
        rw [h.1,h.2];exact r,by intro z;contradiction⟩
    none
  read q <|> {c with reader:=fun b => {worker:=worker b}}.certify? q

structure Visit where
  cursor : Value
  hit : Bool
  output : Value
  mem : Memory
  policy : RunPolicy
  units : Nat

namespace Visit
def call (v : Visit) : Call :=
  ⟨#[some v.cursor,none],v.mem,v.policy,v.units,v.hit,
    if v.hit then #[none,some v.output] else #[some v.output,none],v.mem⟩

variable (model : I → Visit)
private abbrev Input := Sample (hit ∘ model)
private def world (b) (x : Input model b) : Env Unit Bool :=
  let v := model x.val
  {scalar _ := 0,object out := if out then v.output else v.cursor,memory _ := v.mem,policy:=v.policy,units:=v.units}
private def pattern (b : Bool) : Pattern Unit Bool :=
  ⟨#[.object false,.vacant],b,if b then #[.vacant,.object true] else #[.object true,.vacant],0⟩
private theorem meaning (b) (x : Input model b) :
    (pattern b).eval (world model b x)=(model x.val).call := by
  have h : (model x.val).hit=b := x.property
  unfold call;rw [h];cases b <;> rfl

variable {p : Checked} (read : ∀ q, Option (Implementation (call ∘ model) p q))
def certify? (q : CheckedProc) : Option (Implementation (call ∘ model) p q) :=
  let paths : Cases (call ∘ model) Bool Unit Bool p :=
    ⟨[false,true],by decide,hit ∘ model,world model,pattern,meaning model,fun _ => {}⟩
  paths.forward? read q
end Visit
end Vive.Core.Reference.Library.Adapter
