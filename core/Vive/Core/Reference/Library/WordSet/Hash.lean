-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Digest
import Vive.Core.Reference.Library.WordDeque.Image
import Vive.Core.Reference.Library.Adapter.Formula.Reader
import Vive.Core.Reference.Library.Adapter.Structure

/-! The same resident can be hashed by value or through a loan.
    Its digest selects a chain and its length bounds the fold. -/
namespace Vive.Core.Reference.Library.WordSet

def hash (key : UInt64) : UInt64 := Vive.Collections.mixKey (Digest.update Digest.seed key)

class Key (K : Type) extends WordDeque.Resident K where
  digest : K → UInt64
  work : K → Nat

instance : Key UInt64 where
  toResident := inferInstance
  digest := hash
  work _ := 0

@[simp] theorem word_digest (w : UInt64) : Key.digest w=hash w := rfl

namespace Hash
open Adapter
abbrev Term := Formula Unit
def key : Term := .var ()
def result : Term :=
  Digest.finish (Formula.binary .mul (Formula.lit Digest.seed ^^^ key) 1099511628211)
theorem formula (w : UInt64) : result.eval (fun _ => w)=hash w := rfl

structure Input (K : Type := UInt64) where
  w : K
  m : Memory
  policy : RunPolicy
variable {K : Type} [Key K]
def frame (ref : Bool) (w : K) (h : UInt64) : Slots :=
  let v := WordDeque.Resident.value w
  #[some (if ref then .reference v else v),word h]
def spec (ref : Bool) (x : Input K) : Call :=
  ⟨frame ref x.w 0,x.m,x.policy,Key.work x.w,true,frame ref x.w (Key.digest x.w),x.m⟩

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

abbrev Certificate (r : Bool) (p : Checked) (q : CheckedProc) (K : Type := UInt64) [Key K] :=
  Implementation (spec (K:=K) r) p q
class Select (K : Type) [Key K] where
  read? : ∀ r p q, Option (Certificate r p q K)

def raw? (r : Bool) (p : Checked) (q : CheckedProc) : Option (Certificate r p q) := do
  let c ← (worker p).check q (pat r).args (pat r).out true
  return ⟨c.cost,fun x => by
    have h := c.executes x
    cases r <;> exact h⟩
instance : Select UInt64 where read? := raw?

end Hash

end Vive.Core.Reference.Library.WordSet
