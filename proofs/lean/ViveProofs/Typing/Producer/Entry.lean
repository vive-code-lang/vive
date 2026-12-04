-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Declared.BindingNames
import ViveProofs.Typing.Producer

/-! Public formal names may have private working slots in the body.
    The slot check resolves declared loans in that visible namespace. -/
namespace ViveProofs.Typing.Producer

open Vive.Core Vive.Core.Typing
open Check (names initialState)

/-- Private copies preserve the lookup of every declared loan origin. -/
def ExitNames (d : Proc) :=
  let v := ValueInputs.bodyScope d
  ∀ ok, v.args.map (v.liveOnExit ok) = d.args.map (d.liveOnExit ok)

instance : Decidable (ExitNames d) := by unfold ExitNames; infer_instance

theorem ExitNames.produced {o : Admission.Origin} (ok : o.Produces input mode excluded p)
    (member : q ∈ p.procs) : ExitNames q.decl := ok.working_exit member

theorem ExitNames.ordinary (values : d.valueInputs = []) (staged : d.stagedResults = []) : ExitNames d := by
  intro ok
  simp [ValueInputs.bodyScope,values,staged,Id.run,pure]

def Names (d : Proc) := ∀ s ∈ d.slots, ∀ n ∈ s.roots,
  (names (ValueInputs.bodyScope d)).idxOf n = (names d).idxOf n

theorem Names.produced {o : Admission.Origin} (ok : o.Produces input mode excluded p)
    (member : q ∈ p.procs) : Names q.decl := (ok.scopeNames member).origins

theorem Names.ordinary (value : d.valueInputs = []) (staged : d.stagedResults = []) : Names d := by
  intro _ _ _ _
  simp [ValueInputs.bodyScope,value,staged,Id.run,pure]

def Unrooted (d : Proc) := ∀ s ∈ d.slots, s.origins = none

theorem Unrooted.names (h : Unrooted d) : Names d := by
  intro s mem n root
  simp [Slot.roots,h _ mem] at root

theorem Issued.names (made : Issued q c t) : Check.names c.scope.decl = Check.names (ValueInputs.bodyScope q.decl) := by
  have h := congrArg Check.names made.visible
  simpa only [Check.names,Admission.frameDecl_names] using h.symm

theorem Issued.body (made : Issued q c t) : c.scope.decl.body = q.decl.body := by
  have h := congrArg Proc.body made.visible
  change (ValueInputs.bodyScope q.decl).body = c.scope.decl.body at h
  simpa using h.symm

theorem Issued.childWindows (made : Issued q c t) : c.scope.decl.childWindows = q.decl.childWindows := by
  have h := congrArg Proc.childWindows made.visible
  change (ValueInputs.bodyScope q.decl).childWindows = c.scope.decl.childWindows at h
  simpa using h.symm

theorem Issued.args (made : Issued q c t) : c.scope.decl.args.length = q.decl.args.length := by
  have h := congrArg (fun d : Proc => d.args.length) made.visible
  change (ValueInputs.bodyScope q.decl).args.length = c.scope.decl.args.length at h
  simpa using h.symm

@[simp] theorem home_origins (s : Slot) : (Admission.home s).origins = s.origins := by
  unfold Admission.home Admission.unpool
  split <;> rfl

@[simp] theorem home_live (s : Slot) : (Admission.home s).live = s.live := by
  unfold Admission.home Admission.unpool
  split <;> rfl

@[simp] theorem home_initial (ns : List String) (s : Slot) :
    initialState ns (Admission.home s) = initialState ns s := by simp [initialState,origins]

theorem Issued.indices (made : Issued q c t) (ns : Names q.decl) (s : Slot) (mem : s ∈ c.scope.decl.slots)
    (r : String) (root : r ∈ s.roots) : (Check.names c.scope.decl).idxOf r = (Check.names q.decl).idxOf r := by
  have m : Admission.home s ∈ Admission.layout c.scope.decl := List.mem_map.mpr ⟨s,mem,rfl⟩
  rw [←made.layout] at m
  obtain ⟨v,m,eq⟩ := List.mem_map.mp m
  have here := congrArg Slot.origins eq
  simp only [home_origins] at here
  rw [made.names]
  exact ns _ m _ (by simpa [Slot.roots,here] using root)

theorem Issued.start (made : Issued q c t) (ids : Names q.decl)
    (hit : c.slots.mapM (Check.entrySlot c.scope.decl) = .ok v) : v = entry (env p q.decl plan) := by
  rw [made.slots] at hit
  rw [Check.entrySlot_map hit (made.indices ids),Check.entry_eq]
  have h := congrArg (List.map (initialState (Check.names q.decl))) made.layout
  simp only [Admission.layout,List.map_map,Function.comp_def,home_initial] at h
  simpa [env] using congrArg List.toArray h.symm

theorem slot_eq (p : Checked) (d : Proc) (plan : CallFrame.Plan) (i : Nat) :
    (env p d plan).slot i = d.slots[i]! := by
  cases h : d.slots[i]? <;> simp [Env.slot,env,getElem!_def,h]

theorem scope_slot (h : Check.Flow.Configured c) (i : Nat) : c.scope.slot i = c.scope.decl.slots[i]! := by
  obtain ⟨_,d,_,_,_,rfl⟩ := h
  change d.slots.toArray[i]! = _
  simp [getElem!_def,Check.Flow.config,Check.Flow.setup]

theorem Issued.home (made : Issued q c t) (i : Nat) :
    Admission.home ((env p q.decl plan).slot i) = Admission.home (c.scope.slot i) := by
  rw [slot_eq,scope_slot made.recorded.trace.configured]
  exact Admission.layout_home made.layout i

theorem Issued.origins (made : Issued q c t) (i : Nat) :
    ((env p q.decl plan).slot i).origins = (c.scope.slot i).origins := by
  simpa using congrArg Slot.origins (made.home (p := p) (plan := plan) i)

theorem Issued.ty (made : Issued q c t) (i : Nat) :
    (env p q.decl plan).ty i = (c.scope.slot i).ty := by
  simpa [Env.ty] using congrArg (fun s : Slot => s.ty) (made.home (p := p) (plan := plan) i)

theorem Issued.declared (made : Issued q c t) (ids : Names q.decl)
    (parent : (c.scope.slot i).origins = some o) (hit : Check.declaredLoan c.scope.decl o = .ok v) :
    (env p q.decl plan).roots i = some v := by
  have eq : ((env p q.decl plan).slot i).origins = some o := (made.origins i).trans parent
  have mem : c.scope.slot i ∈ c.scope.decl.slots := by
    rw [scope_slot made.recorded.trace.configured] at parent ⊢
    by_cases h : i < c.scope.decl.slots.length
    · rw [getElem!_pos c.scope.decl.slots i h]; exact List.getElem_mem _
    rw [getElem!_neg c.scope.decl.slots i h] at parent
    contradiction
  apply Check.declaredLoan_eq eq hit
  intro n root
  exact made.indices ids _ mem n (by simpa [Slot.roots,parent] using root)

theorem Issued.unnamed (made : Issued q c t) (empty : (c.scope.slot i).origins = none) :
    (env p q.decl plan).roots i = none := by simp [Env.roots,Vive.Core.Typing.origins,made.origins,empty]

end ViveProofs.Typing.Producer
