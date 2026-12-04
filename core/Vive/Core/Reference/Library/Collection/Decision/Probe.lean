-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Decision.Model
import Vive.Core.Reference.Library.Collection.Decision.Plan

/-! The word-level probe agrees with an unbounded midpoint
    throughout the valid interval. A singleton still lends
    its resident and leaves a final order decision. -/
namespace Vive.Core.Reference.Library.Collection

namespace Decision

def input (src : Slice) (a b m f word : UInt64) : Input where
  store key := match key.kind with | .slice => src.data | k => Store.blank k
  scalar k := if k="base" then a else if k="remaining" then b else if k="middle" then m else if k="found" then f else word
  mem := src.mem
  policy := src.policy
def Scan.env (s : Scan) := input s.src s.base.toUInt64 s.len.toUInt64 0 (bit s.hit).toUInt64 0
def Reply.env (r : Reply) := input r.scan.src r.scan.base.toUInt64 r.scan.remaining.toUInt64 r.scan.mid.toUInt64 0 r.word
namespace Scan
variable (s : Scan)
theorem begun (src : Slice) : Plan.start.spec (start src).env=opened src := rfl
@[simp] theorem size_ : index s.env Plan.rem=s.len := UInt64.toNat_ofNat_of_lt' s.fit.1
theorem half_ : index s.env Plan.half=s.half := by
  change (s.len.toUInt64 >>> 1).toNat=_
  rw [UInt64.toNat_shiftRight,UInt64.toNat_ofNat_of_lt' s.fit.1,Nat.shiftRight_eq_div_pow];rfl
theorem mid_ : index s.env Plan.middle=s.mid := by
  have base : index s.env Plan.base=s.base := UInt64.toNat_ofNat_of_lt' s.fit.2.1
  rw [Plan.middle,Laws.add _ (by rw [base,half_];exact s.fit.2.2.1),base,half_]
theorem got (h : s.active) : Plan.src.get s.env (index s.env Plan.middle)=some s.query := by
  rw [mid_];exact s.present h
theorem query_ (h : s.active) : value s.env Plan.loan=Value.reference s.query := by
  change Value.reference ((Plan.src.get s.env (index s.env Plan.middle)).getD _)=_
  rw [s.got h];rfl
theorem role_ (width : index s.env n=s.remaining) : value s.env (Plan.role Plan.base Plan.middle n)=s.pending := by
  have base : evaluate s.env Plan.base=s.base.toUInt64 := rfl
  have mid : evaluate s.env Plan.middle=s.mid.toUInt64 := by rw [←mid_];simp [index]
  have rem : evaluate s.env n=s.remaining.toUInt64 := by rw [←width];simp [index]
  simp [Plan.role,role,pending,base,mid,rem]
private theorem chosen (h : s.active) :
    ∃ n : Scalar,index s.env n=s.remaining ∧ Plan.probe.answer s.env=
      ⟨true,[Plan.data,none,Plan.role Plan.base Plan.middle n,Plan.loan],[]⟩ := by
  have exists_ : Question.test s.env (.has Plan.src Plan.middle) := by
    change (Plan.src.get s.env _).isSome=true; rw [s.got h];rfl
  simp only [Plan.probe,Contract.answer,Adapter.Diagram.eval,Laws.eq,Laws.atZero,size_,half_,Nat.ne_of_gt h,decide_false,
    Bool.false_eq_true,↓reduceIte,exists_]
  by_cases last : s.half=0
  · exact ⟨0,by simp [remaining,last],by simp [last,success,Adapter.Diagram.eval]⟩
  · refine ⟨Plan.rem-Plan.half,?_,by simp [last,success,Adapter.Diagram.eval]⟩
    rw [Laws.sub _ (by rw [half_,size_];unfold half;omega),size_,half_,remaining,if_neg last]
theorem probed : Plan.probe.spec s.env=s.probe := by
  by_cases live : s.active
  · obtain ⟨n,w,e⟩ := s.chosen live
    simp only [Contract.spec,e,interpret,List.map_cons,Option.map,s.role_ w,s.query_ live,probe,if_pos live];rfl
  · have zero : s.len=0 := Nat.eq_zero_of_not_pos live
    simp only [Contract.spec,Contract.answer,Plan.probe,Adapter.Diagram.eval,Laws.eq,Laws.atZero,size_,zero,decide_true,↓reduceIte,probe,if_neg live];rfl
theorem finished : Plan.result.spec s.env=s.result := by
  simp only [Plan.result,Contract.spec,Contract.answer,Adapter.Diagram.eval,Laws.eq,Laws.atZero,size_,decide_eq_true_eq,result]
  split <;> rfl
end Scan
def begin? := Delegate.lift Scan.opened (fun s=>(Scan.start s).env) Scan.begun
def probe? := Delegate.lift Scan.probe Scan.env Scan.probed
def result? := Delegate.lift Scan.result Scan.env Scan.finished
end Decision

end Vive.Core.Reference.Library.Collection
