-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Disjoint.Charges
import Vive.Core.Reference.Library.WordMap.Disjoint.Reader
import Vive.Core.Reference.Library.Adapter.Visit

namespace Vive.Core.Reference.Library.WordMap.Disjoint
open Adapter
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K]

private inductive Arg where | map | view | held | values deriving DecidableEq
private def accepts (r : Request K) := r.outcome==.accepted
private def public_ (b : Bool) (x : Sample (accepts (K:=K)) b) : Env Unit Arg where
  scalar _ := 0
  object
    | .map => x.val.r.map | .view => x.val.r.view
    | .held => x.val.batch.held | .values => x.val.batch.resultStore
  units := x.val.work+x.val.r.n
  policy := x.val.r.policy
  memory
    | 0 => x.val.mem
    | _ => x.val.memory x.val.outcome
private def pattern (b : Bool) : Pattern Unit Arg :=
  let input := #[.object .map,.object .view,.vacant,.vacant]
  ⟨input,b,if b then #[.vacant,.object .view,.object .held,.object .values] else input,1⟩
private theorem meaning (b : Bool) (x : Sample (accepts (K:=K)) b) :
    (pattern b).eval (public_ b x)=x.val.result := by
  have h : (x.val.outcome==.accepted)=b := x.property
  simp only [Request.result,h];cases b <;>rfl

def open? [QueryKey.Reader K] [DecidableEq Instr] (p : Checked) (q : CheckedProc) :
    Option (Implementation (Request.result (K:=K)) p q) :=
  let paths : Cases (Request.result (K:=K)) Bool Unit Arg p :=
    ⟨[false,true],by decide,accepts,public_,pattern,meaning,fun _ => {}⟩
  paths.forward? (certify? p) q

end Vive.Core.Reference.Library.WordMap.Disjoint
