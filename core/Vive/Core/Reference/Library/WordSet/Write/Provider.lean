-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Write.Reader

/-! The raw Core signature and its ordinary exit frames. -/
namespace Vive.Core.Reference.Library.WordSet.Write

namespace Provider
open Adapter

def args (r : Request) (b : Bool) := if b then #[some r.t.owner,word r.key,none] else #[some r.t.owner,word r.key]
def output (r : Request) (b : Bool) (k : Path b) :=
  let t := some (result k r).t.owner
  if b then #[t,if k.ok then none else word r.key,if k.ok then word (flag k.adds) else none] else #[t,word r.key]
def spec (b : Bool) (r : Request) : Call :=
  let k := path b r
  ⟨args r b,r.mem,r.policy,r.t.top,k.ok,output r b k,(result k r).mem⟩
def pat (k : Path b) : Pattern Mark Part :=
  let p := (owner false).symbol
  let t := (next k).symbol
  let args := if b then #[p,reg .key,.vacant] else #[p,reg .key]
  let out := if b then #[t,if k.ok then .vacant else reg .key,if k.ok then lit (flag k.adds) else .vacant] else #[t,reg .key]
  ⟨args,k.ok,out,mem k⟩
private theorem meaning (k : Path b) (x : Group k) : (pat k).eval (env k x)=spec b x.val := by
  unfold spec; rw [x.property]
  simp only [output,←newOwner x,←memory x]
  have node : (env k x).value (next k).symbol=some ((next k).value (model k x)) := Payload.render ..
  cases b <;> simp only [Pattern.eval,pat,args,Bool.false_eq_true,↓reduceIte,Env.slots,List.map_toArray,List.map_cons,List.map_nil,node]
  · rfl
  · cases k.ok <;> rfl
def certify? (b : Bool) (p : Checked) (q : CheckedProc) : Option (Implementation (spec b) p q) :=
  Cases.certify? (spec:=spec b) {Write.paths p b with pattern:=pat,meaning:=meaning} q

end Provider

end Vive.Core.Reference.Library.WordSet.Write
