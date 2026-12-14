-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapDisjoint.Domain
import Vive.Core.Reference.Library.MapDisjoint.Progress
import Vive.Core.Reference.Library.MapDisjoint.Reader
import Vive.Core.Reference.Library.Adapter.Visit

namespace Vive.Core.Reference.Library.MapDisjoint
open Adapter

private def checker (p : Checked) : Flow.Flexible scheme p := ⟨phases,covers,reader p,sound⟩
private def price (n : Nat) : Cost := ⟨n*3,n*2⟩

private theorem run (c : Flow.Proof scheme.invariant p q) (vac : VacantLocals q 18) (r : Request) :
    (spec r).runs p q ((price c.rate).bound r.batch.keys.size) := by
  have h := c.runs (start r)
  have le : c.rate*scheme.invariant.potential (start r) ≤ (price c.rate).bound r.batch.keys.size := by
    change c.rate*(2*r.batch.keys.size+3) ≤ c.rate*3+c.rate*2*r.batch.keys.size
    rw [Nat.mul_add,Nat.mul_assoc];omega
  unfold Call.runs
  rw [Machine.frame,entry_vacant_locals vac]
  exact h.extend le

def worker? (p : Checked) (q : CheckedProc) : Option (Implementation spec p q) := do
  if vac : VacantLocals q 18 then
    let c ← (checker p).certify? q
    return ⟨price c.rate,run c vac⟩
  none

private inductive Arg where | held | values | map deriving DecidableEq
private def accepts (r : Request) := r.batch.aligned
private def public_ (b : Bool) (x : Sample accepts b) : Env Unit Arg where
  scalar _ := 0
  object
    | .held => x.val.batch.held
    | .values => x.val.batch.resultStore
    | .map => (x.val.batch.refill 0 x.val.batch.keys.size).mapOwner
  units := x.val.batch.keys.size
  policy := x.val.policy
  memory i := if i=0 then x.val.mem else x.val.batch.released x.val.mem
private def pattern (b : Bool) : Pattern Unit Arg :=
  let input := #[.object .held,.object .values,.vacant]
  ⟨input,b,if b then #[.vacant,.vacant,.object .map] else input,if b then 1 else 0⟩
private theorem meaning (b : Bool) (x : Sample accepts b) :
    (pattern b).eval (public_ b x)=spec x.val := by
  have h : x.val.batch.aligned=b := x.property
  simp only [spec,h];cases b <;>rfl

def certify? (p : Checked) (q : CheckedProc) : Option (Implementation spec p q) :=
  let paths : Cases spec Bool Unit Arg p := ⟨[false,true],by decide,accepts,public_,pattern,meaning,fun _ => {}⟩
  paths.forward? (worker? p) q

end Vive.Core.Reference.Library.MapDisjoint
