-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.WordHash
import Vive.Core.Reference.Library.Adapter.Formula.Reader
import Vive.Core.Reference.Library.Adapter.Structure

/-! A word set hashes both its incoming words and resident
    references through the same seeded fold and final mixer. -/
namespace Vive.Core.Reference.Library.WordSet

def hash (key : UInt64) : UInt64 := Vive.Collections.mixKey ((14695981039346656037 ^^^ key)*1099511628211)

namespace Hash
open Adapter
abbrev Term := Formula Unit
def key : Term := .var ()
def result : Term :=
  let x := Formula.binary .mul (14695981039346656037 ^^^ key) 1099511628211
  let x := Formula.binary .mul (x ^^^ (x >>> 30)) 13787848793156543929
  let x := Formula.binary .mul (x ^^^ (x >>> 27)) 10723151780598845931
  x ^^^ (x >>> 31)
theorem formula (w : UInt64) : result.eval (fun _ => w)=hash w := rfl

structure Input where
  w : UInt64
  m : Memory
  policy : RunPolicy
def frame (ref : Bool) (w h : UInt64) : Slots := #[if ref then some (.reference (.word w)) else word w,word h]
def spec (ref : Bool) (x : Input) : Call :=
  ⟨frame ref x.w 0,x.m,x.policy,0,true,frame ref x.w (hash x.w),x.m⟩

abbrev Obj := Payload Term Unit
private def arg (ref : Bool) : Obj := if ref then .ref (.word (.ref key)) else .word (.ref key)
private def pat (ref : Bool) : Pattern Term Obj :=
  ⟨#[(arg ref).symbol,.word (.lit 0)],true,#[(arg ref).symbol,.word (.ref result)],0⟩
private def values (x : Input) : Env Unit Unit where
  scalar _ := x.w
  object _ := .word 0
  policy := x.policy
  memory _ := x.m
private def env (x : Input) := Formula.adapt (values x)
private def worker (p : Checked) : Reader (World.structured env) p where
  primitive := structured? env
  calculate op a b :=
    let n := Formula.binary op (Formula.get a) (Formula.get b)
    some ⟨n.asNumber,fun x => by
      change op.eval ((env x).number a) ((env x).number b) = (env x).number n.asNumber
      rw [env,Formula.asNumber_eq,Formula.eval_apply,Formula.number,Formula.number]⟩

abbrev Certificate (r : Bool) (p : Checked) (q : CheckedProc) := Implementation (spec r) p q
def raw? (r : Bool) (p : Checked) (q : CheckedProc) : Option (Certificate r p q) := do
  let c ← (worker p).check q (pat r).args (pat r).out true
  return ⟨c.cost,fun x => by
    have h := c.executes x
    cases r <;> exact h⟩
end Hash

end Vive.Core.Reference.Library.WordSet
