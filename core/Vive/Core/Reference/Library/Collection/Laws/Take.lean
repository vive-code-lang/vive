-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Take
import Vive.Core.Reference.Library.Collection.Laws.Iterator

/-! The constructor moves its allocation only on the successful
    range check. Closing returns it with the remaining bounds. -/
namespace Vive.Core.Reference.Library.Collection

namespace Take
open Sequence (buffer low high)
open Laws
open Adapter (Diagram)
variable (r : Input)
def owner := buffer.encode r
def start := index r low
def stop := index r high
def valid := start r≤stop r ∧ stop r≤buffer.len r
instance : Decidable (valid r) := inferInstanceAs (Decidable (_ ∧ _))
def endpoints := [Value.word (evaluate r low),.word (evaluate r high)]
def pair := Value.record [owner r,Value.record (endpoints r)]
private theorem token_eq : value r (token low high)=pair r := by
  simp [token,pair,endpoints]; rfl

def expected : Adapter.Call :=
  let before := [some (owner r)] ++ (endpoints r).map some ++ [none]
  let after := if valid r then [none] ++ (endpoints r).map some ++ [some (pair r)] else before
  ⟨before.toArray,r.mem,r.policy,0,decide (valid r),after.toArray,r.mem⟩
theorem create_exact (fit : bounded buffer r) : create.spec r=expected r := by
  have bound := atLength r buffer fit
  have eq : value r (store buffer)=owner r := rfl
  by_cases a : index r low ≤ index r high <;> by_cases b : index r high ≤ buffer.len r <;>
    simp [Contract.spec,Contract.answer,create,args,len,expected,valid,start,stop,endpoints,
      Diagram.eval,a,b,bound,success,refuse,interpret,token_eq,eq]

theorem close_exact : close.spec r =
    ⟨#[some (pair r),none,none,none],r.mem,r.policy,0,true,([none,some (owner r)]++(endpoints r).map some).toArray,r.mem⟩ := by
  have eq : value r (store buffer)=owner r := rfl
  simp [Contract.spec,Contract.answer,close,endpoints,Diagram.eval,success,interpret,token_eq,eq]
end Take

end Vive.Core.Reference.Library.Collection
