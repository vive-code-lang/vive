-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Scan.Machine

/-! The comparison preheader captures exactly the common
    interval that the ordinary traversal is about to inspect.
    A failed extent test enters the scalar control path. -/
namespace ViveProofs.Renderer.Views.Scan
open Vive C.Views C.Views.Scan
open C.Views.Counted (operand constant bump)

variable {t : Plan} {w : C.Views.Worker} {s : Slots} {idx limit : UInt64} {left right : Descriptor}
variable {get : Program.Resolver}

def fits (first stop : UInt64) (a b : Descriptor) := first < stop ∧ stop ≤ a.len ∧ stop ≤ b.len
instance : Decidable (fits x y a b) := by unfold fits; infer_instance

theorem opening (k : Inspection w t) (lo : readWord s k.regs.index = some idx) (hi : readWord s k.regs.stop = some limit)
    (a : readView s k.regs.first = some left) (b : readView s k.regs.second = some right) :
    t.open? w.vars s = some (if fits idx limit left right then some ⟨t,idx,limit,left,right⟩ else none) := by
  obtain ⟨key,_,_,l,r,eq,top⟩ := k.shape.vars
  have x := integer (cell key lo)
  have y := integer (cell top hi)
  simp only [Plan.open?,eq,operand,x,y,Option.some_bind,Option.bind_eq_bind,getView,l,r,a,b,fits]
  by_cases lt : idx < limit
  · by_cases first : limit ≤ left.len
    · by_cases second : limit ≤ right.len <;> simp [lt,first,second]
    · simp [lt,first]
  · simp [lt]

theorem selected (k : Inspection w t) (lo : readWord s k.regs.index = some idx) (hi : readWord s k.regs.stop = some limit)
    (a : readView s k.regs.first = some left) (b : readView s k.regs.second = some right)
    (width : w.vars.length ≤ s.size) (restart : Returning w.params.length ks) :
    ∃ l, (l = t.choices.yes ∨ l = t.choices.no) ∧ CountedLoop.Follows
      (Program.ordinary get w ⟨l,s,m⟩ ks) (Program.openScan get w ⟨loc,s,m⟩ ks Packed.portable t) := by
  rw [Program.openScan,opening k lo hi a b]
  by_cases ok : fits idx limit left right
  · refine ⟨t.testLabel,.inl rfl,?_⟩
    simp only [if_pos ok]
    let job := Job.mk t idx limit left right
    have cur : At job.begin w k.path k.regs s s :=
      ⟨k.shape,width,.refl s,⟨a,b,hi,ok.2⟩,lo,True.intro,by simp [permitted,Job.begin,Phase.point,Plan.points]⟩
    have track : Tracked w ks (some job.begin) ⟨loc,s,m⟩ ⟨t.testLabel,s,m⟩ := ⟨restart,.active cur⟩
    have edge : w.fetch t.testLabel = some (.branch t.condition (k.path.label t t.enter.point) t.edges.equal) := cur.line
    have run := advance (get:=get) track
    rw [Program.advance,edge] at run
    exact run
  · refine ⟨t.direct,.inr rfl,?_⟩
    simp only [if_neg ok]
    exact .same

end ViveProofs.Renderer.Views.Scan
