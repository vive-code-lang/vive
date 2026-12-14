-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ContentKey.Operations
import Vive.Core.Reference.Library.Adapter.Formula.Reader

/-! Follow the seed, length-prefixed fold and final mixing operations
    in the selected hash pipeline. -/
namespace Vive.Core.Reference.Library.OwnerKey.Hash
open Adapter ContentKey
variable {K : Type} [ContentKey K]
private abbrev Term := Formula Unit
structure Input (K : Type) where
  key : K
  policy : RunPolicy
  mem : Memory
def method (initial : Option UInt64) (x : Input K) : Call :=
  ⟨#[some (view x.key),initial.map Value.word],x.mem,x.policy,units x.key,true,#[some (view x.key),word (digest x.key)],x.mem⟩

def spec := method (K:=K) none

private def values (x : Input K) : Env Unit Unit where
  scalar _ := fold x.key Digest.seed
  object _ := view x.key
  policy := x.policy
  memory _ := x.mem
  units := units x.key
private abbrev env (x : Input K) := Formula.adapt (values x)
private def args (v : Symbol Term Unit) : Template Term Unit := #[.object (),v]
private def folded : Term := .var ()

variable [Operations K]

private def calls [DecidableEq Instr] (p : Checked) : Summarize (env (K:=K)) p := fun q f m => do
  if h : f=args (.word (.lit Digest.seed)) then
    let c ← Operations.fold? (K:=K) p q
    return ⟨true,args (.word (.ref folded)),m,c.cost,false,fun x => by
      rw [h]
      exact c.run x.key Digest.seed,by intro z;contradiction⟩
  none

def read? [DecidableEq Instr] (initial : Option UInt64) (p : Checked) (q : CheckedProc) :
    Option (Implementation (method (K:=K) initial) p q) := do
  let reader : Reader (env (K:=K)) p := {worker:=calls p,calculate:=Formula.calculate values}
  let v := match initial with | none => Symbol.vacant | some n => .word (.lit n)
  let c ← reader.check q (args v) (args (.word (.ref (Digest.finish folded)))) true
  return ⟨c.cost,fun x => by cases initial <;> exact c.executes x⟩

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Implementation (spec (K:=K)) p q) :=
  read? none p q

end Vive.Core.Reference.Library.OwnerKey.Hash
