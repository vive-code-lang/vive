-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Loans.Ancestry
import Vive.Core.Reference.Typing.Stores

/-! When a step grows the resource interpretation, the witnesses for
    its scoped descriptors continue to refer to the original values.
    This allows pool creation and completion inside a tracked call. -/
namespace Vive.Core.Reference.Typed.Loans
open Typing
open FrameOccupancy.Composition (Inputs)

def world (p : Checked) (root : String) (n : Notes) (policy : RunPolicy) (source : Memory) (names : List String := []) :=
  {Typed.world p root n policy source with holds := fun r => @Trace r names p root n policy}

/-- At a native boundary, the descriptor obligation applies to well-typed
    actual parameters in a valid incoming store. -/
def Supplies (p : Checked) (source : Memory) (oracle : Provider.Oracle σ) (names : List String := []) :=
  ∀ name target leaf, Machine.findProc p name = .ok target → target.decl.nativeLeaf = some leaf →
    ∀ args mem host out next r, Stores r p source mem → @Inputs r p.records target.decl args →
      Stored.Bound names target.decl args args → oracle leaf args mem host out next →
      ∃ t, Later r t ∧ Stores t p source out.mem ∧ PromisedExit target.decl args out.ok out.slots ∧
        @Outcome t p.records target.decl args out.ok out.slots names

theorem Supplies.typed (h : Supplies p source oracle) : Typed.Supplies p source oracle := by
  intro name target leaf found kind args mem host out next r valid inputs reply
  obtain ⟨t,later,stores,promise,done⟩ := h name target leaf found kind args mem host out next r valid inputs Stored.Bound.empty reply
  exact ⟨t,later,stores,promise,done.typed⟩

theorem closed_supply (p : Checked) (source : Memory) (names : List String := []) : Supplies p source (@Provider.closed σ) names := by
  unfold Supplies
  intros; contradiction

theorem world_rules (typed : WellTyped p root n) (dispatch : Dispatch p root n)
    (concrete : Instantiated p root n) (forms : RecordForms p.records) (tags : WordTags p.records)
    (direct : Stored.Valid names p root n) (supplied : Supplies p source oracle names) :
    (world p root n policy source names).Rules p policy oracle where
  jump h fetch := Ancestry.jump h typed dispatch fetch
  preflight h fetch no := Ancestry.preflight h typed dispatch fetch no
  op h fetch stores ran := by
    obtain ⟨t,later,valid,active⟩ := Typed.Stores.step stores typed dispatch forms tags h.active fetch ran
    exact ⟨t,later,valid,(Ancestry.extend h later.1).step typed dispatch concrete fetch ran active⟩
  call h site prep found ordinary stores := by
    obtain ⟨child,restore⟩ := Ancestry.call h typed dispatch concrete direct site prep found ordinary
      (Stores.literals stores _ (List.mem_of_find?_eq_some found))
    exact ⟨child,fun t weak => restore t weak.1⟩
  foreign h site prep found native stores answer := by
    have hit := Provider.resolved found
    have args := Active.arguments h.active typed concrete site prep hit
    obtain ⟨t,later,valid,ok,slots⟩ := supplied _ _ _ found native _ _ _ _ _ _ stores args
      (Ancestry.arguments h typed concrete direct site prep hit) answer
    exact ⟨t,later,valid,(Ancestry.extend h later.1).foreign typed dispatch concrete site prep hit native ok slots⟩

variable {r : Resources}

theorem prefix_stores (typed : WellTyped p root n) (dispatch : Dispatch p root n)
    (concrete : Instantiated p root n) (forms : RecordForms p.records) (tags : WordTags p.records)
    (direct : Stored.Valid names p root n) (supplied : Supplies p source oracle names) (stores : Stores r p source m)
    (lookup : p.findProc? root = some q) (args : Inputs p.records q.decl values)
    (run : Provider.Prefix p policy oracle q values m state f stack final next)
    (stored : Stored.Bound names q.decl values values := by exact Vive.Core.Reference.Typed.Loans.Stored.Bound.empty) :
    ∃ t, Later r t ∧ Stores t p source final ∧ ∃ initial, @Ancestry t p root n policy f.proc initial f.pc f.slots names :=
  (world_rules typed dispatch concrete forms tags direct supplied).prefix_ stores (.entry typed (stores.enter typed lookup args) (stored.enter (q:=q) args.arity)) run

theorem returned_stores (typed : WellTyped p root n) (dispatch : Dispatch p root n)
    (concrete : Instantiated p root n) (forms : RecordForms p.records) (tags : WordTags p.records)
    (direct : Stored.Valid names p root n) (supplied : Supplies p source oracle names) (stores : Stores r p source m)
    (lookup : p.findProc? root = some q) (args : Inputs p.records q.decl values)
    (run : Provider.Execution p policy oracle (Machine.frame q values) [] m host (.returned ok slots) final state)
    (stored : Stored.Bound names q.decl values values := by exact Vive.Core.Reference.Typed.Loans.Stored.Bound.empty) :
    ∃ t, Later r t ∧ Stores t p source final ∧ @Outcome t p.records q.decl values ok slots names := by
  have arity := args.arity
  obtain ⟨t,later,store,pc,active,exit_⟩ := (world_rules typed dispatch concrete forms tags direct supplied).returned
    stores (.entry typed (stores.enter typed lookup args) (stored.enter (q:=q) args.arity)) run
  exact ⟨t,later,store,Ancestry.outcome active typed direct arity exit_⟩

end Vive.Core.Reference.Typed.Loans
