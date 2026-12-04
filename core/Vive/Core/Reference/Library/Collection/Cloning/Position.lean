-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Cloning.Transfer
import Vive.Core.Reference.Library.Collection.Compacting.Opening

/-! Clone-from acquisition pairs a shared source with an
    equally long destination interval. All endpoint and length
    checks take place before the destination is transferred. -/
namespace Vive.Core.Reference.Library.Collection

namespace Cloning

namespace Transfer
open Compacting.Plan
def left_ := hi-lo
def args : List (Option Term) := [buf,bits lo,bits hi,none]
def good := P.role_ (started lo hi) 0
def init : Contract :=
  let no := declined args
  let ok := done [none,bits lo,bits hi,good]
  paths args (.branch (.cmp .le lo hi) (.branch (.cmp .eq left_ Cloning.count)
    (.branch (.cmp .le hi Compacting.Plan.count) (.branch (.edit (start lo)) ok no) no) no) no)
structure Pair where
  dst : Compacting.Start
  source : Subarray Value
  small : source.size<2^64
namespace Pair
variable (p : Pair)
abbrev left := p.dst.low.toNat
abbrev right := p.dst.high.toNat
abbrev valid := p.dst.valid false ∧ p.right-p.left=p.source.size
def slot : Slot := ⟨p.dst.scan false,p.source,0,.word 0⟩
def spec : Adapter.Call :=
  let args_ := [some p.dst.buffer,word p.dst.low,word p.dst.high,none]
  p.slot.call args_ (if p.valid then some [none,word p.dst.low,word p.dst.high,some p.slot.token] else none)
def env : Input := {p.dst.env with
  store:=fun k=>match k.kind with | .slice=>p.source | f=>p.dst.storage f}
local notation "r" => p.env
private theorem open_ (v : p.valid) : value r good=p.slot.token := by
  have a : value r (started lo hi)=(p.dst.scan false).token := by
    have h : p.dst.valid false := v.1
    have b : value r (start lo).removed=(p.dst.scan false).value := by
      rw [Compacting.Scan.value,Compacting.Start.taken];rfl
    have w : index r (hi-lo)=(p.dst.scan false).left := by
      rw [Laws.sub _ (show index r lo ≤ index r hi from h.1),Compacting.Start.count _ _ h];rfl
    have t : evaluate r (hi-lo)=(p.dst.scan false).left.toUInt64 := by rw [←w];simp [index]
    simp [started,role,Compacting.Scan.token,t,b]
  simp [good,P.role_,a];rfl
private theorem chosen :
    init.answer r=(if p.valid then done [none,bits lo,bits hi,good] else declined Transfer.args).eval (Question.test r) := by
  have l : index r lo=p.left := rfl
  have u : index r hi=p.right := rfl
  have n : index r Compacting.Plan.count=p.dst.data.size := UInt64.toNat_ofNat_of_lt' p.dst.bound
  have s : index r Cloning.count=p.source.size := UInt64.toNat_ofNat_of_lt' p.small
  have ok : Question.test r (.edit (start lo))=decide (p.left≤p.dst.data.size) := by
    change (!(p.left>p.dst.data.size))=_
    by_cases h : p.left≤p.dst.data.size <;> simp [h,Nat.not_lt.mpr,Nat.lt_of_not_ge]
  have cond : p.valid ↔ p.left≤p.right ∧ p.right-p.left=p.source.size ∧ p.right≤p.dst.data.size := by
    change (_∧_)∧_ ↔ _; exact ⟨fun ⟨⟨a,b⟩,c⟩=>⟨a,c,b⟩,fun ⟨a,c,b⟩=>⟨⟨a,b⟩,c⟩⟩
  simp only [init,paths,Contract.answer,Adapter.Diagram.eval,Laws.le,Laws.eq,l,u,n,s,ok,decide_eq_true_eq,cond]
  by_cases valid : p.left≤p.right
  · have d : index r left_=p.right-p.left := Laws.sub _ valid
    by_cases size : p.right-p.left=p.source.size
    · by_cases inside : p.right≤p.dst.data.size
      · simp [valid,d,size,inside,Nat.le_trans valid inside]
      · simp [valid,d,size,inside]
    · simp [valid,d,size]
  · simp [valid]
theorem begun : init.spec r=p.spec := by
  simp only [Contract.spec,chosen,spec]
  by_cases v : p.valid
  · simp only [if_pos v,done,success,Adapter.Diagram.eval,interpret,List.map_cons,Option.map,p.open_ v]
    rfl
  · simp only [if_neg v];rfl
end Pair
def begin? := Delegate.lift Pair.spec Pair.env Pair.begun
end Transfer
end Cloning

end Vive.Core.Reference.Library.Collection
