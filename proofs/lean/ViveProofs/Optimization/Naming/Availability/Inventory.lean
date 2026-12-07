-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Availability.CallStep

/-! Checked source operands determine the allocated frame’s SSA interpretation on both outgoing edges. -/
namespace ViveProofs.Optimization.Naming.Availability
open Vive.Core SSA SSA.Builder
open Vive.Core.Typing

theorem resultSize (g : Env) (f : Frame) (op : Vive.Core.Op) (ok) : (result g f op ok).size = f.size :=
  List.foldlRecOn (motive:=fun a : Frame => a.size = f.size) _ _ rfl (fun a h _ _ => by simpa)

private theorem cleaned {d : Proc} (h : i ∈ (Builder.cleanup d).get) :
    i < d.slots.length ∧ cleanSlot (env p d plan) i := by
  simp only [Builder.cleanup,List.toList_toArray] at h
  obtain ⟨⟨s,j⟩,mem,eq⟩ := List.mem_filterMap.mp h
  split at eq <;> try contradiction
  rename_i yes
  cases eq
  have at_ := List.mem_zipIdx_iff_getElem?.mp mem
  simp only [Nat.sub_zero] at at_
  have bound := (List.getElem?_eq_some_iff.mp at_).1
  refine ⟨bound,?_⟩
  simp only [cleanSlot,Env.ty,Env.slot,env,List.getElem?_toArray,at_,Option.getD_some]
  rw [Bool.and_comm]
  exact yes

theorem cleanup (size : f.size = d.slots.length) :
    let g := env p d plan
    Evidence (labels g code) (mark f) (mark (result g f (.bank .cleanup) true)) (effect d calls pc (.step (.bank .cleanup) y n)) := by
  let g := env p d plan
  refine ⟨by intro _ h; contradiction,?_,rfl⟩
  intro i v mem
  obtain ⟨_,which,eq⟩ := List.mem_map.mp mem
  cases eq
  obtain ⟨inside,ok⟩ := cleaned (p:=p) (plan:=plan) which
  change mark (applyChanges f (((List.range f.size).filter (cleanSlot g)).map (·,SlotState.vacant))) _ = false
  refine paint (size ▸ inside) ?_ (.inr ⟨.vacant,List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr (size ▸ inside),ok⟩)⟩)
  intro s hit
  obtain ⟨_,_,eq⟩ := List.mem_map.mp hit
  cases eq
  rfl

theorem unchanged {cfg : CFG} (no : Naming.changes cfg.effects[pc]! exit = []) : Dynamic.Advances cfg tag_ pc exit s s := by
  constructor
  · intro _ _ sel; have m := sel.1; rw [no] at m; contradiction
  · intro _ _ mem; rw [no] at mem; contradiction
  exact fun _ _ => rfl

theorem preflight {cfg : CFG} : Dynamic.Advances cfg tag_ pc .preflight s s := unchanged rfl

def Covers (g : Env) (d : Proc) (code : Array Vive.Core.Instr) (calls : Signatures) (pc : Nat) (f : Frame) (op : Vive.Core.Op) :=
  ReadsOf (cfg d code calls).effects[pc]! (mark f) ∧ ∀ ok,
    Dynamic.Advances (cfg d code calls) (labels g code) pc (Calls.side ok) (mark f) (mark (result g f op ok))

variable {d : Proc} {code : Array Vive.Core.Instr} {calls : Signatures} {pc : Nat} {r : ReadMap}

theorem Evidence.covers (h : Evidence (labels (env p d plan) code) (mark f) (mark (result (env p d plan) f (r.operation raw) true))
      (effect d calls pc (.step raw y n)))
    (failure : result (env p d plan) f (r.operation raw) false = f) (size : f.size = d.slots.length)
    (bound : Bound calls (env p d plan)) (visit : ProcFlow.Visited code pc) (hit : code[pc]? = some (.step raw y n)) :
    Covers (env p d plan) d code calls pc f (r.operation raw) := by
  let g := env p d plan
  have at_ := effect_at (d:=d) (calls:=calls) visit hit
  have info := h
  rw [←at_] at info
  refine ⟨info.reads,?_⟩
  intro side
  cases side
  · rw [failure]; exact unchanged info.refusal
  constructor
  · intro i v sel; exact info.stores i _ sel.1
  · intro i j mem; exact info.stores i _ mem
  intro i safe
  by_cases hi : i < d.slots.length
  · have succ := safe (by rwa [width])
    rw [at_] at succ
    have ok : Untouched d calls (fun _ => []) pc (.step raw y n) i := ⟨succ,by rw [h.refusal]; exact keeps_nil⟩
    simp only [mark,getElem!_def,ok.result bound hi r]
  have out := resultSize (env p d plan) f (r.operation raw) true
  unfold mark
  rw [getElem!_neg _ _ (by omega),getElem!_neg _ _ (by omega)]

theorem producer (types : HasOperands (env p d plan) raw) (size : f.size = d.slots.length)
    (call : ∀ n ts args ws, raw = .call n ts args ws → Obligations (env p d plan) f raw)
    (ok : Check.transfer c pc (SlotState.hasLoan f) f raw = .ok out)
    (bound : Bound calls (env p d plan)) (visit : ProcFlow.Visited code pc) (hit : code[pc]? = some (.step raw y n)) :
    Covers (env p d plan) d code calls pc f (r.operation raw) := by
  let g := env p d plan
  by_cases plain : Primitive raw
  · have h : Plain.localOp raw := by unfold Plain.localOp; split <;> first | contradiction | rfl
    have s := evidence plain (ordinary (g:=g) plain hit) types size ok r (deferred:=deferredLiteral d)
      (rets:=returned d (.step raw y n)) (clean:=Builder.cleanup d) (calls:=calls) (keep:=fun _ => []) (y:=y) (n:=n)
    exact s.covers (Plain.failure ((Plain.local_eq r raw).trans h)) size bound visit hit
  unfold Primitive at plain
  split at plain <;> try contradiction
  · obtain ⟨reads_,sends⟩ := Calls.certify types (call _ _ _ _ rfl) (checked ok) size rfl bound visit hit
    rw [r.call]
    exact ⟨reads_,sends⟩
  exact Evidence.covers (r:=r) (cleanup size) rfl size bound visit hit

end ViveProofs.Optimization.Naming.Availability
