-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Domains.Transfer
import ViveProofs.Execution.Domains.Application
import ViveProofs.Execution.Domains.Frame
import Vive.Core.Reference.Typing.Active

/-! The declarative types of reached operands govern their mathematical values across calls, returns and provider prefixes. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

def Instruction (params : Array Slot) : Instr → Prop
  | .step op .. => Enabled params op
  | _ => True
instance (params ins) : Decidable (Instruction params ins) := by unfold Instruction; split <;> infer_instance

def Program (p : Checked) := ∀ q ∈ p.procs, ∀ ins ∈ q.code.toList, Instruction q.decl.slots.toArray ins
instance (p) : Decidable (Program p) := by unfold Program; infer_instance

def AtSites (p : Checked) (root : String) (n : Notes) :=
  ∀ {q pc op y z}, Reached p root n q pc → q.code[pc]? = some (.step op y z) → Enabled q.decl.slots.toArray op

theorem Program.sites (all : Program p) (typed : WellTyped p root n) : AtSites p root n := by
  intro q pc op y z reach fetch
  exact all q (reachable_typed typed reach).1 _ (List.mem_of_getElem? (i:=pc) (by simpa using fetch))

/-- Provider implementations supply the declared status and preserve
    refinements for arguments satisfying those refinements. -/
def Reply : Provider.Supply := fun d args ok slots =>
  Values d.args.toArray args → Typed.PromisedExit d args ok slots ∧ Values d.args.toArray slots

structure Active (p : Checked) (root : String) (n : Notes) (policy : RunPolicy)
    (q : CheckedProc) (input : Slots) (pc : Nat) (s : Slots) : Prop where
  atPC : Typed.Position p root n policy q input pc s
  width : s.size = q.decl.slots.length
  values : Values q.decl.slots.toArray s

private theorem enter (typed : WellTyped p root n) (pos : Typed.Position p root n policy q (entrySlots q args) 0 (entrySlots q args))
    (arity : args.size = q.decl.args.length) (valid : Values q.decl.args.toArray args) :
    Active p root n policy q (entrySlots q args) 0 (entrySlots q args) :=
  ⟨pos,by simp [entrySlots,arity,Proc.slots],valid.enter arity (typed.atProc q (reachable_typed typed pos.reached).1).1.1⟩

private theorem application (h : Active p root n policy q input pc s) (typed : WellTyped p root n)
    (concrete : Typed.Instantiated p root n) (site : q.code[pc]? = some (.step (.call name ts xs ws) y z))
    (prep : prepareCall s xs ws = .ok (some (args,views))) (found : p.procs.find? (·.decl.name == name) = some target) :
    args.size = target.decl.args.length ∧ Values target.decl.args.toArray args ∧
      ∀ slots, Values target.decl.args.toArray slots → Values q.decl.slots.toArray (restoreArgs (moveArgs s xs) xs (restoreParents views slots)) := by
  cases concrete h.atPC.toVisited site
  obtain ⟨which,app,_⟩ := Typed.call_operands typed h.atPC.reached site found
  have width : s.size = (env p q.decl n.plan).slots.size := by simpa [env] using h.width
  exact ⟨(prepare_size prep).trans app.2.1,h.values.arguments width app prep,fun _ values => h.values.resume width which app prep values⟩

theorem simulation (typed : WellTyped p root n) (dispatch : Typed.Dispatch p root n)
    (concrete : Typed.Instantiated p root n) (sites : AtSites p root n) :
    Provider.Simulation p policy Reply (Active p root n policy) := by
  let base := Typed.simulation (policy:=policy) typed dispatch
  exact {
    jump := fun h site => ⟨base.jump h.atPC site,h.width,h.values⟩
    preflight := fun h site prep => ⟨base.preflight h.atPC site prep,h.width,h.values⟩
    op := fun h site ran => by
      have reach := h.atPC.reached
      exact ⟨base.op h.atPC site ran,(Reference.run_size ran).trans h.width,
        h.values.advance (Typed.local_operands typed reach site).1 (sites reach site) ran⟩
    call := fun h site prep found ordinary => by
      obtain ⟨child,saved⟩ := base.call h.atPC site prep found ordinary
      obtain ⟨arity,args,resume⟩ := application h typed concrete site prep found
      refine ⟨enter typed child arity args,?_⟩
      rintro ok slots ⟨pc,active,ret⟩
      exact ⟨saved ok slots ⟨pc,active.atPC,ret⟩,by simpa [restoreArgs_size,moveArgs_size] using h.width,resume slots active.values.formals⟩
    foreign := fun h site prep found native answer => by
      obtain ⟨_,args,resume⟩ := application h typed concrete site prep found
      obtain ⟨promise,valid⟩ := answer args
      exact ⟨base.foreign h.atPC site prep found native promise,by simpa [restoreArgs_size,moveArgs_size] using h.width,resume _ valid⟩ }

/-- At every reached program counter, the mathematical value of each
    occupied refined slot satisfies its declaration. -/
theorem prefix_values (typed : WellTyped p root n) (dispatch : Typed.Dispatch p root n)
    (concrete : Typed.Instantiated p root n) (sites : AtSites p root n) (supplied : Provider.Supplies p oracle Reply)
    (lookup : p.findProc? root = some q) (arity : args.size = q.decl.args.length) (valid : Values q.decl.args.toArray args)
    (run : Provider.Prefix p policy oracle q args m host f stack final state) :
    Values f.proc.decl.slots.toArray f.slots := by
  obtain ⟨_,active⟩ := (simulation typed dispatch concrete sites).prefix_ supplied
    (enter typed (.enter typed (.enter lookup)) arity valid) run
  exact active.values

theorem returned (typed : WellTyped p root n) (dispatch : Typed.Dispatch p root n)
    (concrete : Typed.Instantiated p root n) (sites : AtSites p root n) (supplied : Provider.Supplies p oracle Reply)
    (lookup : p.findProc? root = some q) (arity : args.size = q.decl.args.length) (valid : Values q.decl.args.toArray args)
    (run : Provider.Execution p policy oracle (Machine.frame q args) [] m host (.returned ok slots) final state) :
    Values q.decl.args.toArray slots := by
  obtain ⟨_,active,_⟩ := (simulation typed dispatch concrete sites).returned supplied
    (enter typed (.enter typed (.enter lookup)) arity valid) run
  exact active.values.formals

end ViveProofs.Execution.Domains
