-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Saturation
import Vive.Core.Check.Origin

/-! The body-visible frame and the final public declaration share
    a physical layout. Value inputs rename their working slots and
    literal registration numbers the regions after admission. -/

namespace Vive.Core.Admission

open Check Result

def home (s : Slot) := unpool {s with name := "",binding := none}

def layout (d : Proc) := d.slots.map home

@[simp] theorem home_ty (s : Slot) : (home s).ty = s.ty := by
  unfold home unpool
  split <;> rfl

private theorem unpool_home (s : Slot) : home (unpool s) = home s := by
  unfold unpool
  split
  · rfl
  rename_i lit eq
  unfold home unpool
  have literal : ({s with name := "",binding := none} : Slot).byteLiteral = some lit := eq
  simp only [literal]
  rfl

private theorem plain_layout (d : Proc) : layout (beforePromising d) = layout d := by
  simp only [layout,beforePromising,Proc.slots,List.map_append,List.map_map,Function.comp_def,unpool_home]

theorem bodyScope_layout (d : Proc) : layout (ValueInputs.bodyScope d) = layout d := by
  unfold ValueInputs.bodyScope
  split <;> try rfl
  simp only [pure_bind,pure,bind,Id.run,layout,Proc.slots,List.map_append,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro s _
  split <;> rfl

private theorem placed_layout : layout (PlaceOperands.lower plan scope d code).1 = layout d := by
  unfold PlaceOperands.lower
  split <;> rfl

private theorem live_layout : layout (LoanLiveness.elaborate callees quiet d code).1 = layout d := by
  unfold LoanLiveness.elaborate
  split <;> rfl

theorem resolveBody_layout (hit : resolveBody p scope methods d = .ok b) : layout b.decl = layout b.scope := by
  unfold resolveBody at hit
  by_cases leaf : d.nativeLeaf.isSome || d.isMethod
  · simp only [if_pos leaf] at hit
    repeat' split at hit
    all_goals cases Except.ok.inj hit; rfl
  simp only [if_neg leaf,pure_bind] at hit
  obtain ⟨_,_,hit⟩ := bind_ok hit
  obtain ⟨⟨_,_⟩,_,hit⟩ := bind_ok hit
  obtain ⟨prepared,_,hit⟩ := bind_ok hit
  obtain ⟨code,_,hit⟩ := bind_ok hit
  cases Except.ok.inj hit
  exact placed_layout.trans (bodyScope_layout _).symm

theorem Body.elaborate_layout {b : Body} (same : layout b.decl = layout b.scope) :
    layout (b.elaborate callees quiet).decl = layout (b.elaborate callees quiet).input := by
  by_cases leaf : b.decl.nativeLeaf.isSome || b.decl.isMethod
  · simp only [elaborate,if_pos leaf]; exact same
  simp only [elaborate,if_neg leaf]
  exact live_layout.trans same

theorem Origin.Frame.layout {o : Origin} {b : Body} (frame : o.Frame q (o.candidate b))
    (resolve : resolveBody o.source o.scope o.raw.methods d = .ok b) :
    Admission.layout q.decl = Admission.layout (o.candidate b).input := by
  have h := congrArg Admission.layout frame.decl
  simp only [plain_layout] at h
  exact h.trans (Body.elaborate_layout (resolveBody_layout resolve))

theorem layout_types (eq : layout d = layout t) : d.slots.map (·.ty) = t.slots.map (·.ty) := by
  have e := congrArg (List.map (fun s : Slot => s.ty)) eq
  simpa only [layout,List.map_map,Function.comp_def,home_ty] using e

theorem layout_size (eq : layout d = layout t) : d.slots.length = t.slots.length := by
  simpa [layout] using congrArg List.length eq

theorem layout_home (eq : layout d = layout t) (i : Nat) : home d.slots[i]! = home t.slots[i]! := by
  have here := congrArg (fun xs : List Slot => xs[i]?) eq
  simp only [layout,List.getElem?_map] at here
  rw [getElem!_def,getElem!_def]
  cases left : d.slots[i]? <;> cases right : t.slots[i]? <;> simp_all

theorem layout_ty (eq : layout d = layout t) (i : Nat) : d.slots[i]!.ty = t.slots[i]!.ty := by
  simpa only [home_ty] using congrArg (fun s : Slot => s.ty) (layout_home eq i)

def Origin.config (o : Origin) (b : Body) := Flow.config o.source b.input b.code o.batch.withoutErr (o.batch.plan b)

theorem Origin.Frame.recorded {o : Origin} (frame : o.Frame q b) (real : q.decl.nativeLeaf.isNone) (impl : q.decl.isMethod = false) :
    ∃ states, Flow.Recorded (o.config b) (q.cleanup,q.occupancy,q.implicitForgets) states :=
  Flow.recorded (frame.flow real impl)

end Vive.Core.Admission
