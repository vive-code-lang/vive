-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Loans.Ancestry
import Vive.Core.Reference.Typing.Stores

/-! When a step grows the resource interpretation, the witnesses for
    its scoped descriptors continue to refer to the original values.
    This allows pool creation and completion inside a tracked call. -/
namespace Vive.Core.Reference.Typed.Loans
open Typing
open FrameOccupancy.Composition (Inputs)

def world (p : Checked) (root : String) (n : Notes) (policy : RunPolicy) (source : Memory) :=
  {Typed.world p root n policy source with holds := fun r => @Ancestry r p root n policy}

/-- At a native boundary, the descriptor obligation applies to well-typed
    actual parameters in a valid incoming store. -/
def Supplies (p : Checked) (source : Memory) (oracle : Provider.Oracle σ) :=
  ∀ name target leaf, Machine.findProc p name = .ok target → target.decl.nativeLeaf = some leaf →
    ∀ args mem host out next r, Stores r p source mem → @Inputs r p.records target.decl args →
      oracle leaf args mem host out next →
      ∃ t, Later r t ∧ Stores t p source out.mem ∧ PromisedExit target.decl args out.ok out.slots ∧
        @Outcome t p.records target.decl args out.ok out.slots

theorem Supplies.typed (h : Supplies p source oracle) : Typed.Supplies p source oracle := by
  intro name target leaf found kind args mem host out next r valid inputs reply
  obtain ⟨t,later,stores,promise,done⟩ := h name target leaf found kind args mem host out next r valid inputs reply
  exact ⟨t,later,stores,promise,done.typed⟩

theorem closed_supply (p : Checked) (source : Memory) : Supplies p source (@Provider.closed σ) := by
  unfold Supplies
  intros; contradiction

theorem world_rules (typed : WellTyped p root n) (dispatch : Dispatch p root n)
    (concrete : Instantiated p root n) (forms : RecordForms p.records) (tags : WordTags p.records)
    (direct : DirectReturns p root n) (supplied : Supplies p source oracle) :
    (world p root n policy source).Rules p policy oracle where
  jump h fetch := Ancestry.jump h typed dispatch fetch
  preflight h fetch no := Ancestry.preflight h typed dispatch fetch no
  op h fetch stores ran := by
    have rule := Typed.world_rules (policy:=policy) typed dispatch concrete forms tags supplied.typed
    obtain ⟨t,later,valid,active⟩ := rule.op h.active fetch stores ran
    exact ⟨t,later,valid,(Ancestry.extend h later.1).step typed dispatch concrete fetch ran active⟩
  call h site prep found ordinary stores := by
    obtain ⟨child,restore⟩ := Ancestry.call h typed dispatch concrete direct site prep found ordinary
      (Stores.literals stores _ (List.mem_of_find?_eq_some found))
    exact ⟨child,fun t weak => restore t weak.1⟩
  foreign h site prep found native stores answer := by
    have hit := Provider.resolved found
    have args := Active.arguments h.active typed concrete site prep hit
    obtain ⟨t,later,valid,ok,slots⟩ := supplied _ _ _ found native _ _ _ _ _ _ stores args answer
    exact ⟨t,later,valid,(Ancestry.extend h later.1).foreign typed dispatch concrete site prep hit native ok slots⟩

variable {r : Resources}

theorem prefix_stores (typed : WellTyped p root n) (dispatch : Dispatch p root n)
    (concrete : Instantiated p root n) (forms : RecordForms p.records) (tags : WordTags p.records)
    (direct : DirectReturns p root n) (supplied : Supplies p source oracle) (stores : Stores r p source m)
    (lookup : p.findProc? root = some q) (args : Inputs p.records q.decl values)
    (run : Provider.Prefix p policy oracle q values m state f stack final next) :
    ∃ t, Later r t ∧ Stores t p source final ∧ ∃ initial, @Ancestry t p root n policy f.proc initial f.pc f.slots :=
  (world_rules typed dispatch concrete forms tags direct supplied).prefix_ stores (.entry typed (stores.enter typed lookup args)) run

theorem returned_stores (typed : WellTyped p root n) (dispatch : Dispatch p root n)
    (concrete : Instantiated p root n) (forms : RecordForms p.records) (tags : WordTags p.records)
    (direct : DirectReturns p root n) (supplied : Supplies p source oracle) (stores : Stores r p source m)
    (lookup : p.findProc? root = some q) (args : Inputs p.records q.decl values)
    (run : Provider.Execution p policy oracle (Machine.frame q values) [] m host (.returned ok slots) final state) :
    ∃ t, Later r t ∧ Stores t p source final ∧ @Outcome t p.records q.decl values ok slots := by
  have arity := args.arity
  obtain ⟨t,later,store,pc,active,exit_⟩ := (world_rules typed dispatch concrete forms tags direct supplied).returned
    stores (.entry typed (stores.enter typed lookup args)) run
  exact ⟨t,later,store,Ancestry.outcome active typed direct arity exit_⟩

end Vive.Core.Reference.Typed.Loans
