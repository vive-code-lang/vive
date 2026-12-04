-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Ordinal.Reserve
import ViveProofs.Renderer.Views.Preheader.Admission

/-! Admission binds the source operands at the exact dispatch
    frame, before the first iteration mutates any of them. -/
namespace ViveProofs.Renderer.Views.Ordinal
open Vive Core Reference Native ViewC.Group Native.ViewC.Ordinal Renderer.Views.Group
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root}
    {im : Image p root sym unit cfg extraRule} {f : Member p unit.definitions} {mode : Option (ViewC.Projection.Body cfg f)}
variable (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s cs loc mode)
open Vive.Core.Native.ViewC.Group.Preheader (Term Ready)
open C.Views.Preheader (schedule)
open Renderer.Views.Preheader (context Entered count_exact window_exact)
open Vive.Core.Native.ViewC.Ordinal (Schedule)

private theorem inputs {g : C.Views.Preheader.Guard} (ready : Ready f pc g) :
    Term f pc false (schedule g.count).start ∧ Term f pc false (schedule g.count).limit ∧
      (schedule g.count).params.step ≠ 0 := by
  have h := ready.count
  cases e : g.count <;> rw [e] at h
  · exact ⟨h.2,h.1,by change (1:UInt64) ≠ 0; decide⟩
  · exact h

include typed cur in
private theorem window {g : C.Views.Preheader.Guard} (ready : Ready f pc g)
    (ok : Entered g (C.Views.lookup f.worker.vars cs) k) (mem : w ∈ g.after.filterMap (window? f.worker.vars)) :
    Fits w s k := by
  obtain ⟨c,member,hit⟩ := List.mem_filterMap.mp mem
  have terms := ready.after c member
  have pass := ok.after c member
  cases c
  · contradiction
  obtain ⟨_,base,more⟩ := Option.bind_eq_some.mp hit
  obtain ⟨_,size,done⟩ := Option.bind_eq_some.mp more
  cases done
  obtain ⟨x,b,start⟩ := observe typed cur (counts:=some k) terms.2 base
  obtain ⟨y,e,extent⟩ := observe typed cur (counts:=some k) terms.1 size
  exact ⟨x,y,start,extent,window_exact (integer e) (integer b) pass⟩

include typed cur in
private theorem pins {g : C.Views.Preheader.Guard} (ready : Ready f pc g) (entered : Entered g (C.Views.lookup f.worker.vars cs) k)
    (v : Optimizer.Elision.Variable) (n : UInt64) (mem : (v,n) ∈ g.before.filterMap (pin? f.worker.vars)) :
    Optimizer.Elision.values s v = n.toNat := by
  obtain ⟨e,listed,eq⟩ := List.mem_filterMap.mp mem
  obtain ⟨a,rfl,slot⟩ := pin_spec eq
  have test_ := ready.before _ listed
  cases test_ with
  | compare _ t _ =>
    obtain ⟨x,value,read⟩ := observe typed cur (counts:=none) t slot
    have lit : Workers.WordVal (Renderer.Views.Preheader.context f cs none) (.literal .u64 n.toNat) n := eval_literal (word_range n)
    have actual := condition (Words.cmp .eq value lit)
    have passed := entered.before _ listed
    have same : x = n := beq_iff_eq.mp (Option.some.inj (actual.symm.trans passed))
    simpa [same] using read

include typed cur in
theorem opened {g : C.Views.Preheader.Guard} (ready : Ready f pc g)
    (entered : Entered g (C.Views.lookup f.worker.vars cs) k)
    (known : Schedule.parse? f.worker.vars g = some spec) : ∃ x y, Opened spec s x y k := by
  obtain ⟨_,first,more⟩ := Option.bind_eq_some.mp known
  obtain ⟨_,last,done⟩ := Option.bind_eq_some.mp more
  cases done
  obtain ⟨a,b,nz⟩ := inputs ready
  obtain ⟨x,u,start⟩ := observe typed cur (counts:=none) a first
  obtain ⟨y,v,stop⟩ := observe typed cur (counts:=none) b last
  have count := count_exact u v nz entered.measured
  refine ⟨x,y,start,stop,count,pins typed cur ready entered,?_⟩
  intro w h
  rcases List.mem_append.mp h with h | h
  · exact window typed cur ready entered h
  · exact reserved typed cur ready entered last start stop count h

include typed cur in
theorem admitted {d : C.Views.Preheader.Dispatch} (ready : Ready f pc d.toGuard) (separate : d.yes ≠ d.no)
    (selected : d.choose (C.Views.lookup f.worker.vars cs) = some d.yes)
    (known : Schedule.parse? f.worker.vars d.toGuard = some spec) : Admitted spec s := by
  obtain ⟨k,entered⟩ := Renderer.Views.Preheader.chosen separate selected
  obtain ⟨x,y,proof⟩ := opened typed cur ready entered known
  exact ⟨x,y,k,proof⟩

end ViveProofs.Renderer.Views.Ordinal
