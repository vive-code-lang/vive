-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Stores

/-! A scalar public input needs no backing supplied by its caller.
    Allocations made while executing the entry acquire their type in
    the store interpretation, including heterogeneous destination pools. -/
namespace Vive.Core.Reference.Typed
open Typing
open FrameOccupancy.Composition (Inputs Shaped layout)

def emptyResources : Resources := ⟨fun _ => False, fun _ => True, fun _ _ => False⟩

theorem empty_stores (p : Checked) (m : Memory) : Stores emptyResources p m m :=
  ⟨⟨fun _ => ⟨fun _ _ h => h.elim, fun _ => True.intro⟩, fun _ h => h.elim⟩,
    .empty (fun _ _ h => h), fun _ _ _ _ _ _ => True.intro⟩

def ScalarEntry (d : Proc) := ∀ a ∈ d.args, a.live → a.ty.isScalar

private theorem scalar_shape (scalar : Ty.isScalar ty) (h : Shaped rs (layout rs ty) v) :
    @Shaped emptyResources rs (layout rs ty) v := by
  let _ : Resources := emptyResources
  cases ty <;> try contradiction
  case integer d =>
    simp only [layout, FrameOccupancy.Composition.Layout.integer] at *
    split at h <;> rename_i dom <;> simp only [dom, ↓reduceIte] <;> cases h <;> constructor
  all_goals cases h; constructor

theorem scalar_parameters (inputs : Inputs rs d args) (entry_ : ScalarEntry d) : @Inputs emptyResources rs d args := by
  obtain ⟨size, live, views, stored⟩ := inputs
  let _ : Resources := emptyResources
  refine ⟨size, live, views, ?_⟩
  intro i a hit held
  obtain ⟨v, read, shape⟩ := stored i a hit held
  exact ⟨_, read, scalar_shape (entry_ _ (List.mem_of_getElem? hit) held) shape⟩

def Internal (p : Checked) := ∀ q ∈ p.procs, q.decl.nativeLeaf = none

theorem Internal.of_closed (h : p.procs.find? (·.decl.nativeLeaf.isSome) = none) : Internal p := by
  intro q hit
  simpa using (List.find?_eq_none.mp h q hit)

theorem Internal.supplies (h : Internal p) (source : Memory) (oracle : Provider.Oracle σ) : Supplies p source oracle := by
  intro _ _ _ hit native
  rw [h _ (List.mem_of_find?_eq_some (Provider.resolved hit))] at native
  contradiction

theorem Internal.calls (h : Internal p) : LocalCalls p root n :=
  fun _ _ hit => h _ (List.mem_of_find?_eq_some (Provider.resolved hit))

/-- The physical slot row at an observed PC is obtained directly from
    the declarative typing, including when a callee allocates a pool. -/
theorem prefix_scalars (typed : WellTyped p root n) (dispatch : Dispatch p root n policy)
    (concrete : Instantiated p root n) (forms : RecordForms p.records) (tags : WordTags p.records)
    (supplied : Supplies p m oracle) (entry_ : ScalarEntry q.decl)
    (lookup : p.findProc? root = some q) (args : Inputs p.records q.decl values)
    (run : Provider.Prefix p policy oracle q values m host f stack final state) :
    ∃ input, Active p root n policy f.proc input f.pc f.slots := by
  obtain ⟨t, _, _, input, active⟩ :=
    prefix_stores typed dispatch concrete forms tags supplied (empty_stores p m) lookup (scalar_parameters args entry_) run
  exact ⟨input, active.extend t.unrestrict⟩

end Vive.Core.Reference.Typed
