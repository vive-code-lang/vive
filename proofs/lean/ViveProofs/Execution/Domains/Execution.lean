-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Domains.Transfer
import ViveProofs.Execution.Domains.Application
import ViveProofs.Execution.Domains.Frame
import Vive.Core.Reference.Typing.Stores

/-! Every present scalar in a reached activation or its nested storage satisfies the declared mathematical refinement. A foreign reply must retain this contract for the arguments and store it receives. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

open FrameOccupancy.Composition (Inputs)
variable {r : Resources}

structure Stores (r : Resources) (p : Checked) (source mem : Memory) : Prop where
  typed : Typed.Stores r p source mem
  pools : Pools r p.records mem

def Parameters [Resources] (rs : List Record) (d : Proc) (ok : Bool) (s : Slots) :=
  Typed.Parameters rs d (d.liveOnExit ok) s ∧ Values rs d.args.toArray s

def Supplies (p : Checked) (source : Memory) (oracle : Provider.Oracle σ) :=
  ∀ name target leaf, Machine.findProc p name = .ok target → target.decl.nativeLeaf = some leaf →
    ∀ args mem host out next r, Stores r p source mem → @Inputs r p.records target.decl args →
      Values p.records target.decl.args.toArray args → oracle leaf args mem host out next →
      ∃ t, Typed.Later r t ∧ Stores t p source out.mem ∧ Typed.PromisedExit target.decl args out.ok out.slots ∧
        @Parameters t p.records target.decl out.ok out.slots

theorem closed_supply (p : Checked) (source : Memory) : Supplies p source (@Provider.closed σ) := by
  unfold Supplies
  intros; contradiction

structure Active [Resources] (p : Checked) (root : String) (n : Notes) (policy : RunPolicy)
    (q : CheckedProc) (input : Slots) (pc : Nat) (s : Slots) : Prop where
  typed : Typed.Active p root n policy q input pc s
  values : Values p.records q.decl.slots.toArray s

theorem Active.state (h : Active p root n policy q input pc s) : State (env p q.decl n.plan) s :=
  ⟨h.values,h.typed.physical.size.trans h.typed.physical.width⟩

def world (p : Checked) (root : String) (n : Notes) (policy : RunPolicy) (source : Memory) :=
  {Typed.world p root n policy source with valid := fun r => Stores r p source, holds := fun r => @Active r p root n policy}

private theorem enter (typed : WellTyped p root n)
    (pos : @Typed.Active r p root n policy q (entrySlots q args) 0 (entrySlots q args))
    (arity : args.size = q.decl.args.length) (valid : Values p.records q.decl.args.toArray args) :
    @Active r p root n policy q (entrySlots q args) 0 (entrySlots q args) :=
  ⟨pos,valid.enter arity (typed.atProc q (reachable_typed typed pos.position.reached).1).1.1⟩

private theorem application (h : @Active r p root n policy q input pc s) (typed : WellTyped p root n)
    (concrete : Typed.Instantiated p root n) (site : q.code[pc]? = some (.step (.call name ts xs ws) y z))
    (prep : prepareCall s xs ws = .ok (some (args,views))) (found : p.procs.find? (·.decl.name == name) = some target) :
    Values p.records target.decl.args.toArray args ∧
      ∀ slots, Values p.records target.decl.args.toArray slots →
        Values p.records q.decl.slots.toArray (restoreArgs (moveArgs s xs) xs (restoreParents views slots)) := by
  cases concrete h.typed.position.toVisited site
  obtain ⟨which,app,_⟩ := Typed.call_operands typed h.typed.position.reached site found
  have width := h.state.width
  exact ⟨h.values.arguments width app prep,fun _ values => h.values.resume width which app prep values⟩

theorem rules (typed : WellTyped p root n) (dispatch : Typed.Dispatch p root n)
    (concrete : Typed.Instantiated p root n) (forms : RecordForms p.records) (tags : Typed.WordTags p.records)
    (supplied : Supplies p source oracle) : (world p root n policy source).Rules p policy oracle where
  jump h site := ⟨h.typed.jump typed dispatch site,h.values⟩
  preflight h site no := ⟨h.typed.preflight typed dispatch site no,h.values⟩
  op h site stores ran := by
    have types := (Typed.local_operands typed h.typed.position.reached site).1
    have backing := Stores.pools stores
    have values := h.state.advance forms tags types (backing.backing stores.typed.pools h.typed.physical) ran
    have pools := backing.advance h.typed.physical h.state types.1 ran
    obtain ⟨t,later,valid,active⟩ := Typed.Stores.step stores.typed typed dispatch forms tags h.typed site ran
    exact ⟨t,later,⟨valid,pools.extend later.1⟩,⟨active,values⟩⟩
  call h site prep found ordinary stores := by
    obtain ⟨child,restore⟩ := h.typed.call typed dispatch concrete site prep found ordinary
      (Typed.Stores.literals stores.typed _ (List.mem_of_find?_eq_some found))
    obtain ⟨vals,resume⟩ := application h typed concrete site prep found
    refine ⟨enter typed child (h.typed.arguments typed concrete site prep found).arity vals,?_⟩
    rintro t weak ok slots ⟨pc,active,ret⟩
    exact ⟨restore t weak.1 ok slots ⟨pc,active.typed,ret⟩,resume slots active.values.formals⟩
  foreign h site prep found native stores answer := by
    have hit := Provider.resolved found
    have caller := h.typed
    have args := h.typed.arguments typed concrete site prep hit
    obtain ⟨values,resume⟩ := application h typed concrete site prep hit
    obtain ⟨t,later,valid,ok,slots,refines⟩ := supplied _ _ _ found native _ _ _ _ _ _ stores args values answer
    exact ⟨t,later,valid,⟨(caller.extend later.1).foreign typed dispatch concrete site prep hit native ok slots,resume _ refines⟩⟩

/-- At every reached program counter, each stored integer represents a
    mathematical value in its declared interval and each Boolean is a bit. -/
theorem prefix_values (typed : WellTyped p root n) (dispatch : Typed.Dispatch p root n)
    (concrete : Typed.Instantiated p root n) (forms : RecordForms p.records) (tags : Typed.WordTags p.records)
    (supplied : Supplies p source oracle) (stores : Stores r p source m)
    (lookup : p.findProc? root = some q) (args : Inputs p.records q.decl values) (valid : Values p.records q.decl.args.toArray values)
    (run : Provider.Prefix p policy oracle q values m host f stack final state) :
    ∃ t, Typed.Later r t ∧ Stores t p source final ∧ ∃ input, @Active t p root n policy f.proc input f.pc f.slots :=
  (rules typed dispatch concrete forms tags supplied).prefix_ stores
    (enter typed (stores.typed.enter typed lookup args) args.arity valid) run

theorem returned (typed : WellTyped p root n) (dispatch : Typed.Dispatch p root n)
    (concrete : Typed.Instantiated p root n) (forms : RecordForms p.records) (tags : Typed.WordTags p.records)
    (supplied : Supplies p source oracle) (stores : Stores r p source m)
    (lookup : p.findProc? root = some q) (args : Inputs p.records q.decl values) (valid : Values p.records q.decl.args.toArray values)
    (run : Provider.Execution p policy oracle (Machine.frame q values) [] m host (.returned ok slots) final state) :
    ∃ t, Typed.Later r t ∧ Stores t p source final ∧ @Parameters t p.records q.decl ok slots := by
  obtain ⟨t,ext,store,_,done,ret⟩ := (rules typed dispatch concrete forms tags supplied).returned stores
    (enter typed (stores.typed.enter typed lookup args) args.arity valid) run
  exact ⟨t,ext,store,done.typed.outputs typed ret,done.values.formals⟩

end ViveProofs.Execution.Domains
