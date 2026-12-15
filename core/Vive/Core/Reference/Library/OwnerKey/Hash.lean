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
def spec (x : Input K) : Call :=
  ⟨#[some (view x.key),none],x.mem,x.policy,units x.key,true,#[some (view x.key),word (digest x.key)],x.mem⟩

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
    let c ← Operations.digest? (K:=K) true p q
    return ⟨true,args (.word (.ref folded)),m,c.cost,false,fun x => by
      rw [h]
      exact c.run x.key Digest.seed,by intro z;contradiction⟩
  if h : f=args (.word (.lit 0)) then
    let c ← Operations.digest? (K:=K) false p q
    return ⟨true,args (.word (.ref (Digest.finish folded))),m,c.cost,false,fun x => by
      rw [h]
      exact c.run x.key 0,by intro z;contradiction⟩
  none

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) :
    Option (Implementation (spec (K:=K)) p q) := do
  let reader : Reader (env (K:=K)) p := {worker:=calls p,calculate:=Formula.calculate values}
  let c ← reader.check q (args .vacant) (args (.word (.ref (Digest.finish folded)))) true
  return ⟨c.cost,fun x => c.executes x⟩

end Vive.Core.Reference.Library.OwnerKey.Hash
