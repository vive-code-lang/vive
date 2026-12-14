-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Cases

/-! A step consumes the cursor on a hit and returns it on a miss.
    Check both caller exits, using the selected loop for the step. -/
namespace Vive.Core.Reference.Library.Adapter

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
private def worker (b : Bool) : Summarize (world model b) p := fun q f m => do
  if h : f=(pattern b).args ∧ m=0 then
    let c ← read q
    return ⟨b,(pattern b).out,0,c.cost,false,fun x => by
      have r := c.executes x.val
      simp only [Function.comp_apply,←meaning model b x] at r
      rw [h.1,h.2];exact r,by intro z;contradiction⟩
  none

def certify? (q : CheckedProc) : Option (Implementation (call ∘ model) p q) :=
  let paths : Cases (call ∘ model) Bool Unit Bool p :=
    ⟨[false,true],by decide,hit ∘ model,world model,pattern,meaning model,fun b => {worker := worker model read b}⟩
  read q <|> paths.certify? q
end Visit
end Vive.Core.Reference.Library.Adapter
