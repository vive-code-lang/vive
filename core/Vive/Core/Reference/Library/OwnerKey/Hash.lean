-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.OwnerKey.Fold
import Vive.Core.Reference.Library.Adapter.Formula.Reader

/-! Follow the seed, length-prefixed fold and final mixing operations
    in the selected hash pipeline. -/
namespace Vive.Core.Reference.Library.OwnerKey.Hash
open Adapter
private abbrev Term := Formula Unit
structure Input where
  key : Key
  policy : RunPolicy
  mem : Memory
def method (initial : Option UInt64) (x : Input) : Call :=
  ⟨#[some x.key.view,initial.map Value.word],x.mem,x.policy,x.key.cells.size,true,#[some x.key.view,word x.key.hash],x.mem⟩

def spec := method none

private def values (x : Input) : Env Unit Unit where
  scalar _ := x.key.fold Digest.seed
  object _ := x.key.view
  policy := x.policy
  memory _ := x.mem
  units := x.key.cells.size
private abbrev env (x : Input) := Formula.adapt (values x)
private def args (v : Symbol Term Unit) : Template Term Unit := #[.object (),v]
private def folded : Term := .var ()

private def calls [DecidableEq Instr] (p : Checked) : Summarize env p := fun q f m => do
  if h : f=args (.word (.lit Digest.seed)) then
    let c ← Fold.certify? q
    return ⟨true,args (.word (.ref folded)),m,⟨6,5⟩,false,fun x => by
      rw [h]
      change Returns _ _ (6+5*x.key.cells.size) _ _ _ _ _
      rw [Nat.add_comm 6]
      exact Fold.Certificate.folds c.down x.key Digest.seed,by intro z;contradiction⟩
  none

def read? [DecidableEq Instr] (initial : Option UInt64) (p : Checked) (q : CheckedProc) :
    Option (Implementation (method initial) p q) := do
  let reader : Reader env p := {worker:=calls p,calculate:=Formula.calculate values}
  let v := match initial with | none => Symbol.vacant | some n => .word (.lit n)
  let c ← reader.check q (args v) (args (.word (.ref (Digest.finish folded)))) true
  return ⟨c.cost,fun x => by cases initial <;> exact c.executes x⟩

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Implementation spec p q) :=
  read? none p q

end Vive.Core.Reference.Library.OwnerKey.Hash
