-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Environment
import ViveProofs.ABI.Mapped.Bodies.Execution
import ViveProofs.ABI.Mapped.Bodies.Unwind

namespace ViveProofs.ABI.Mapped.Bodies.Faults
open Vive.Core Reference Machine Native.MappedC Native.MappedC.Bodies Native.MappedC.Bodies.Faults
open Vive.C.Mapped
open FrameOccupancy

private theorem label_mem {w : Body.Function} (read : w.fetch label = some b) : (label,b) ∈ w.blocks := by
  obtain ⟨_,_,parts,_⟩ := List.lookup_eq_some_iff.mp read
  rw [parts]; simp

private theorem handled {w : Body.Function} (ok : Body.handles w a) : traps w := by
  cases h : a.fault? with
  | none => simp [Body.handles,h] at ok
  | some label =>
    cases hit : w.fetch label with
    | none => simp [Body.handles,h,hit] at ok
    | some b =>
      exact List.any_eq_true.mpr ⟨(label,b),label_mem hit,by simpa [Body.handles,h,hit] using ok⟩

variable {graph : Checked} {name symbol : String} {u : Vive.C.TranslationUnit}
variable (c : Image graph name symbol u) {w : Context} {policy : RunPolicy}

private theorem supported (stack : Stack c.group space mem policy w cells ks cs) :
    supports (unitInventory graph u) w := by
  have member : ∃ k ∈ c.group.keys, (unitInventory graph u).lookup k = some w := by
    cases stack with
    | nil => exact ⟨_,c.group.member,c.group.selected⟩
    | push _ _ _ _ _ child => exact ⟨_,child⟩
  obtain ⟨key,used,hit⟩ := member
  simpa [hit] using List.all_eq_true.mp c.exits key used

private theorem passive_worker (stack : Stack c.group space mem policy w cells ks cs) (trap : traps w.worker) :
    passive graph.records w.proc := by
  have quiet := (Bool.and_eq_true_iff.mp (supported c stack)).1
  simpa [trap] using quiet

private theorem parents (stack : Stack c.group space mem policy w cells ks cs) (trap : traps w.worker) :
    Body.unwind cs = .trapped ∧
      ∀ k ∈ ks, k.caller.slots.size = k.caller.proc.decl.slots.length ∧ passive graph.records k.caller.proc := by
  induction stack with
  | nil => simp [Body.unwind]
  | @push src pc prior ss callee xs call y n target active rest more valid size held link used child read path kept old ih =>
    have route := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (supported c old)).2 _ (label_mem read)
    have found := (Inventory.contains child.2).2
    have handler : Body.handles src.worker call := by simpa [routes,found,trap] using route
    have signed := handled handler
    obtain ⟨ret,all⟩ := ih signed
    refine ⟨by simp [Body.unwind,handler,ret],List.forall_mem_cons.mpr ⟨?_,all⟩⟩
    exact ⟨(moveArgs_size ..).trans size,passive_worker c old signed⟩

def Agreement (c : Image graph name symbol u) (space : Body.Space) (mem : Memory)
    (logical : Result (Stop × Memory)) : Body.State → Prop
  | .trapped => ∃ reason, logical = .ok (.fault reason,mem)
  | other => Status ⟨graph.records,{}⟩ c.group.root.proc space mem logical other

private theorem forward (valid : Composition.Inputs graph.records c.group.root.proc.decl args)
    (paired : Related c.group space mem policy source state)
    (current : Provider.validNext graph policy (Composition.Supply graph.records)
      c.group.root.proc (entrySlots c.group.root.proc args) source) (fuel : Nat) :
    Agreement c space mem (resume (unitInventory graph u) policy fuel source)
      (Body.run space (unitInventory graph u).unit fuel state) := by
  induction fuel generalizing source state with
  | zero =>
    cases paired with
    | returned out => exact ⟨_,rfl,out⟩
    | running => rfl
  | succ n ih =>
    cases paired with
    | returned out => exact ⟨_,rfl,out⟩
    | @running w pc s cells ks cs ok size path point stack =>
      rcases (positioned ok size path point stack).symm with ⟨_,takes,next⟩ | ⟨active,held⟩
      · rw [advance_eq takes,Body.run]
        exact ih next (Provider.Step.valid (Provider.closed_supplies graph _) current (.ordinary (host := ()) takes))
      obtain ⟨i,b,site,read,rule|bad⟩ := ok.sites pc active
      · obtain ⟨_,takes,next⟩ := matched_internal ok site read rule size path held stack
        rw [advance_eq takes,Body.run]
        exact ih next (Provider.Step.valid (Provider.closed_supplies graph _) current (.ordinary (host := ()) takes))
      · cases bad
        have trap : traps w.worker := List.any_eq_true.mpr ⟨_,label_mem read,rfl⟩
        have resolved := (Inventory.contains c.group.selected).1
        have here : releaseSlots (Frame.mk w.proc pc s).unwinding.slots mem = mem :=
          cleared c.frame resolved valid current size (passive_worker c stack trap) [] mem (w.proc.prioritiesAt pc)
        obtain ⟨ret,all⟩ := parents c stack trap
        obtain ⟨_,saved,_⟩ := current
        have prior := suspended c.frame resolved valid saved all mem
        have takes : ∃ why, advance (unitInventory graph u).graph policy ⟨w.proc,pc,s⟩ ks mem =
            .ok (.stop (.fault why) mem) := by
          simp only [advance,site,here,prior]
          exact ⟨_,rfl⟩
        obtain ⟨why,taken⟩ := takes
        rw [advance_eq taken]
        simp only [Body.run,Body.step,read,ret]
        cases n <;> exact ⟨why,rfl⟩

/-- With one budget unit per Core instruction, a fault and all its
    signed handlers perform the same passive unwind. -/
theorem agreement (valid : Composition.Inputs graph.records c.group.root.proc.decl args)
    (entry : Holds ⟨graph.records,{}⟩ space mem (inputs c.group.root.proc) cells (entrySlots c.group.root.proc args))
    (fuel : Nat) :
    Agreement c space mem (exec graph policy fuel (frame c.group.root.proc args) [] mem)
      (Body.invoke space u.definitions symbol cells fuel (types := Body.products u.declarations)) :=
  forward c valid (initial c.group valid.arity entry) ⟨_,.root,.entry⟩ fuel

end ViveProofs.ABI.Mapped.Bodies.Faults
