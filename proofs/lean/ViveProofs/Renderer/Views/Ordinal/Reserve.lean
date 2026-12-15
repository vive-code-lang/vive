-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Ordinal.Capacity
import ViveProofs.Renderer.Views.Ordinal.Operands
import ViveProofs.Renderer.Views.Preheader.Admission
import ViveProofs.Renderer.Views.Preheader.Capacity

/-! Each reserved prefix of the quotient check supplies an
    additional span for the ordinal verifier. Its bound reads
    the same original limit captured before the local count. -/
namespace ViveProofs.Renderer.Views.Ordinal
open Vive Core Reference Native ViewC.Group Native.ViewC.Ordinal Renderer.Views.Group
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root}
    {im : Image p root sym unit cfg extraRule} {f : Member p unit.definitions} {mode : Option (ViewC.Projection.Body cfg f)}
variable (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s cs loc mode)
open Vive.Core.Native.ViewC.Group.Preheader (Term Ready)
open C.Views.Preheader (schedule)
open Renderer.Views.Preheader (Entered context)
open C.Views.Capacity (Test)
open C.Scalar (Expr)
open Vive.Core.Optimizer.Elision (Form)
variable {cap : C.Views.Capacity.Test} {hi : Expr} {x y k : UInt64}
variable {base limit : Form} {hasCount : Bool}

private theorem pair (h : ViewC.Group.Preheader.Test f pc hasCount (.binary r u v)) :
    Term f pc hasCount u ∧ Term f pc hasCount v := by cases h; constructor <;> assumption

private theorem dividend (h : Term f pc hasCount (.binary .div u v)) : Term f pc hasCount u := by cases h <;> assumption

private theorem inputs (h : ViewC.Group.Preheader.Test f pc hasCount (cap.exprFor hi)) :
    Term f pc hasCount hi ∧ Term f pc hasCount (C.Views.Tiling.extent cap.view) := by
  unfold C.Views.Capacity.Test.exprFor at h
  cases tag : cap.offset <;> rw [tag] at h
  · exact ⟨(pair h).1,dividend (pair h).2⟩
  · cases h with | both a b => exact ⟨(pair b).1,(pair a).1⟩

include typed cur in
private theorem one {u : Expr} {counts : Option UInt64} (match_ : capacity? f.worker.vars hi base (.scalar u) = some w)
    (known : ViewC.Group.Preheader.Test f pc counts.isSome u) (run_ : C.Views.test (context f cs counts) u = some true)
    (stop : form? f.worker.vars hi = some limit)
    (start : base.eval (Optimizer.Elision.values s) = x.toNat) (end_ : limit.eval (Optimizer.Elision.values s) = y.toNat)
    (count : k.toNat = y.toNat-x.toNat) : Fits w s k := by
  obtain ⟨⟨_,t⟩,_,more⟩ := Option.bind_eq_some.mp match_
  obtain ⟨_,safe,more⟩ := Option.bind_eq_some.mp more
  obtain ⟨index,view,done⟩ := Option.bind_eq_some.mp more
  have ok : t.stride ≠ 0 ∧ u = t.exprFor hi := by
    by_cases h : t.stride ≠ 0 ∧ u = t.exprFor hi
    · exact h
    · simp [guard,h] at safe
  cases done
  obtain ⟨pos,rfl⟩ := ok
  have field : form? f.worker.vars (C.Views.Tiling.extent t.view) = some (.term (.size index)) := by
    simp [form?,place?,C.Views.Tiling.extent,C.Views.Counted.operand,view]
  obtain ⟨bound,room⟩ := inputs known
  obtain ⟨a,read,eq⟩ := observe typed cur (counts:=counts) bound stop
  obtain ⟨n,length,extent⟩ := observe typed cur (counts:=counts) room field
  have same : a = y := UInt64.toNat_inj.mp (by omega)
  subst a
  obtain ⟨b,valid,yes⟩ := Renderer.Views.Preheader.capacity t pos read length
  exact ⟨x,n,start,extent,strided t x y k n count (yes (Option.some.inj ((condition valid).symm.trans run_)))⟩

include typed cur in
theorem reserved {g : C.Views.Preheader.Guard} (known : Ready f pc g)
    (ok : Entered g (C.Views.lookup f.worker.vars cs) k)
    (stop : form? f.worker.vars (schedule g.count).limit = some limit)
    (start : base.eval (Optimizer.Elision.values s) = x.toNat) (end_ : limit.eval (Optimizer.Elision.values s) = y.toNat)
    (count : (C.Views.Preheader.trip (schedule g.count).params).count? x.toNat y.toNat = some k.toNat)
    (mem : w ∈ capacities f.worker.vars g base) : Fits w s k := by
  cases e : g.count <;> simp only [capacities,e] at mem
  · rw [e] at count stop
    rw [Loops.Trip.unit_count _ rfl rfl rfl rfl (UInt64.toNat_lt x) (UInt64.toNat_lt y)] at count
    obtain ⟨c,used,value_⟩ := List.mem_filterMap.mp mem
    rcases List.mem_append.mp used with before|after
    · obtain ⟨u,atEntry,rfl⟩ := List.mem_map.mp before
      exact one typed cur (counts:=none) value_ (known.before u atEntry) (ok.before u atEntry) stop start end_ (Option.some.inj count.symm)
    cases c
    · exact one typed cur (counts:=some k) value_ (known.after _ after) (ok.after _ after) stop start end_ (Option.some.inj count.symm)
    · contradiction
  · cases mem

end ViveProofs.Renderer.Views.Ordinal
