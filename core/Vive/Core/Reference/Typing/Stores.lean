-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Pools
import Vive.Core.Reference.Typing.Regions

/-! The runtime interpretation can acquire new pool IDs. Text descriptors
    keep their original assignment. A suspended frame remains typed as
    a callee grows the interpretation. -/
namespace Vive.Core.Reference.Typed
open Typing
open FrameOccupancy.Composition (Inputs)

structure Stores (r : Resources) (p : Checked) (source mem : Memory) : Prop where
  regions : Regions r source mem
  pools : Pools r p.records mem
  literals : ∀ q ∈ p.procs, @Literals r q.decl

def Later (r s : Resources) : Prop := r.Extension s ∧ s.text = r.text

def world (p : Checked) (root : String) (n : Notes) (policy : RunPolicy) (source : Memory) : Provider.World Resources where
  later := Later
  now r := ⟨.refl r, rfl⟩
  trans h k := ⟨h.1.trans k.1, k.2.trans h.2⟩
  valid r := Stores r p source
  holds r := @Active r p root n policy

variable {r : Resources}

/-- A native reply preserves borrowed text, maintains the pool types,
    and supplies the declared output parameters for its actual outcome. -/
def Supplies (p : Checked) (origin : Memory) (oracle : Provider.Oracle σ) : Prop :=
  ∀ name target leaf, Machine.findProc p name = .ok target → target.decl.nativeLeaf = some leaf →
    ∀ args mem host out next r, Stores r p origin mem → @Inputs r p.records target.decl args →
      oracle leaf args mem host out next →
      ∃ t, Later r t ∧ Stores t p origin out.mem ∧ PromisedExit target.decl args out.ok out.slots ∧
        @Parameters t p.records target.decl (target.decl.liveOnExit out.ok) out.slots

theorem closed_supply (p : Checked) (source : Memory) : Supplies p source (@Provider.closed σ) := by
  unfold Supplies
  intros; contradiction

private theorem operand_step (stores : Stores r p source m) (typed : WellTyped p root n)
    (dispatch : Dispatch p root n policy) (forms : RecordForms p.records) (tags : WordTags p.records)
    (h : Active p root n policy q input pc s) (fetch : q.code[pc]? = some (.step op y z))
    (ran : runOp policy s m op = .ok out) :
    (world p root n policy source).update r out.mem q input (if out.ok then y else z) out.slots := by
  let g := env p q.decl n.plan
  obtain ⟨types, reads⟩ := local_operands typed h.position.reached fetch
  have regions := stores.regions.advance h.physical types.1 ran
  have before := h.physical.retire op
  have backing := stores.pools.backing (op := op) (g := g) before
  have fresh := stores.regions.fresh (op := op)
  obtain ⟨t, weak, text, bytes, mint, pools⟩ := stores.pools.advance (g := g) before types.1 ran
  have next : Stores t p source out.mem :=
    ⟨regions.cast text bytes, pools, fun q member slot hit b eq => weak.bytes (stores.literals q member slot hit b eq)⟩
  have after := (before.extend weak).step forms tags types reads (backing.extend weak) ran
    (fun d s eq => weak.bytes (fresh d s eq)) mint
  exact ⟨t, ⟨weak, text⟩, next, (h.extend weak).op typed dispatch fetch ran after⟩

theorem world_rules (typed : WellTyped p root n) (dispatch : Dispatch p root n policy)
    (concrete : Instantiated p root n) (forms : RecordForms p.records) (tags : WordTags p.records)
    (supplied : Supplies p source oracle) :
    (world p root n policy source).Rules p policy oracle where
  jump h site := Active.jump h typed dispatch site
  op h site valid ran := operand_step valid typed dispatch forms tags h site ran
  preflight h site no := Active.preflight h typed dispatch site no
  call h site prep found ordinary stores := by
    obtain ⟨entry, ret⟩ := Active.call h typed dispatch concrete site prep found ordinary
      (Stores.literals stores _ (List.mem_of_find?_eq_some found))
    exact ⟨entry, fun t weak => ret t weak.1⟩
  foreign h site prep found native stores answer := by
    have hit := Provider.resolved found
    have args := Active.arguments h typed concrete site prep hit
    obtain ⟨t, later, valid, ok, slots⟩ := supplied _ _ _ found native _ _ _ _ _ _ stores args answer
    exact ⟨t, later, valid, (Active.extend h later.1).foreign typed dispatch concrete site prep hit native ok slots⟩

theorem Stores.enter (stores : Stores r p source m) (typed : WellTyped p root n)
    (lookup : p.findProc? root = some q) (args : Inputs p.records q.decl values) :
    Active p root n policy q (entrySlots q values) 0 (entrySlots q values) :=
  .enter typed (.enter lookup) args (stores.literals q (List.mem_of_find?_eq_some (by simpa only [Checked.findProc?_eq] using lookup)))

/-- The current frame realizes its typing under an extension of the
    original resource interpretation on every actual provider prefix. -/
theorem prefix_stores (typed : WellTyped p root n) (dispatch : Dispatch p root n policy)
    (concrete : Instantiated p root n) (forms : RecordForms p.records) (tags : WordTags p.records)
    (supplied : Supplies p source oracle) (stores : Stores r p source m)
    (lookup : p.findProc? root = some q) (args : Inputs p.records q.decl values)
    (run : Provider.Prefix p policy oracle q values m host f stack final state) :
    ∃ t, Later r t ∧ Stores t p source final ∧ ∃ input, @Active t p root n policy f.proc input f.pc f.slots :=
  (world_rules typed dispatch concrete forms tags supplied).prefix_ stores (stores.enter typed lookup args) run

/-- A returned pool and all earlier typed resources can be passed
    straight to the next invocation with the resulting store. -/
theorem returned_stores (typed : WellTyped p root n) (dispatch : Dispatch p root n policy)
    (concrete : Instantiated p root n) (forms : RecordForms p.records) (tags : WordTags p.records)
    (supplied : Supplies p source oracle) (stores : Stores r p source m)
    (lookup : p.findProc? root = some q) (args : Inputs p.records q.decl values)
    (run : Provider.Execution p policy oracle (Machine.frame q values) [] m host (.returned ok slots) final state) :
    ∃ t, Later r t ∧ Stores t p source final ∧ @Parameters t p.records q.decl (q.decl.liveOnExit ok) slots := by
  obtain ⟨t, later, valid, _, active, exit⟩ := (world_rules typed dispatch concrete forms tags supplied).returned
    stores (stores.enter typed lookup args) run
  exact ⟨t, later, valid, Active.outputs active typed exit⟩

theorem progress_stores (typed : WellTyped p root n) (dispatch : Dispatch p root n policy)
    (concrete : Instantiated p root n) (forms : RecordForms p.records) (tags : WordTags p.records)
    (executes : Sequential p root n) (supplied : Supplies p source oracle) (stores : Stores r p source m)
    (lookup : p.findProc? root = some q) (args : Inputs p.records q.decl values)
    (run : Provider.Prefix p policy oracle q values m host f stack final state) :
    ∃ t, Later r t ∧ Stores t p source final ∧ Reached p root n f.proc f.pc ∧ @Progress t p policy f stack final := by
  obtain ⟨t, later, valid, _, active⟩ := prefix_stores typed dispatch concrete forms tags supplied stores lookup args run
  exact ⟨t, later, valid, active.position.reached, active.progress typed forms concrete executes (valid.regions.textAt typed active)⟩

/-- On a closed reference run, a host-bound store and the physical
    input frame suffice for typed progress through ordinary pools and
    immutable text. The result type includes the exact fuel diagnostic. -/
theorem execution_stores (typed : WellTyped p root n) (dispatch : Dispatch p root n policy)
    (concrete : Instantiated p root n) (forms : RecordForms p.records) (tags : WordTags p.records)
    (executes : Sequential p root n) (closed : LocalCalls p root n) (stores : Stores r p source m)
    (lookup : p.findProc? root = some q) (args : Inputs p.records q.decl values) :
    Outcome p.records q.decl (Machine.exec p policy fuel (Machine.frame q values) [] m) := by
  cases done : Machine.exec p policy fuel (Machine.frame q values) [] m with
  | ok pair =>
    obtain ⟨stop, _⟩ := pair
    cases stop
    · obtain ⟨t, _, _, ret⟩ := returned_stores typed dispatch concrete forms tags (closed_supply p source)
        stores lookup args (Provider.Execution.of_exec (host := ()) done)
      exact .returned (ret.extend t.unrestrict)
    · exact .fault
  | error msg =>
    have only := only_exhaustion (run := done) (by
      intro f stack m run
      obtain ⟨_, _, _, reach, ready⟩ :=
        progress_stores typed dispatch concrete forms tags executes (closed_supply p source) stores lookup args run
      exact ready.closed reach closed)
    rw [only]
    exact .exhausted

end Vive.Core.Reference.Typed
