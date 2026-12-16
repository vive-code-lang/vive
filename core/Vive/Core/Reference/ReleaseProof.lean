-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.ListCounts
import Vive.Core.Reference.Destruction.Stack

/-! Separated owners and handles get one release entry on a fault. An explicit
    destruction worklist has the same effect as recursive release. -/
namespace Vive.Core.Reference.Destruction

/-- Applying a separated inventory returns every live receipt exactly once and restores
    the reservation's entire capacity. -/
theorem Separated.returned (sep : Separated m t) :
    (∀ id ∈ t.owners, (t.apply m).released.toList.count id = 1) ∧
    (∀ key ∈ t.handles, (t.apply m).hostReleased.toList.count key = 1) ∧
    (t.apply m).held + t.capacity = m.held := by
  refine ⟨?_,?_,Nat.sub_add_cancel sep.capacity⟩
  · intro id live
    simp [Inventory.apply, List.count_append, List.count_eq_zero.mpr (sep.liveOwners id live),
      Analysis.ListCounts.count_one sep.uniqueOwners live]
  · intro key live
    simp [Inventory.apply, List.count_append, List.count_eq_zero.mpr (sep.liveHandles key live),
      Analysis.ListCounts.count_one sep.uniqueHandles live]

/-- Under separate starting ownership, each initially owned identity has exactly one receipt
    at a fault. The specified capacities are returned in full. -/
theorem fault_exactly_once (p : Checked) (policy : RunPolicy) (f : Machine.Frame)
    (stack : List Machine.Continuation) (m : Memory) (fault : f.proc.code[f.pc]? = some .fault)
    (held : Accounts (f.unwinding :: stack.map (·.unwinding)) entries) (sep : Separated m (total entries)) :
    ∃ message final, Machine.advance p policy f stack m = .ok (.stop (.fault message) final) ∧
      final = (total entries).apply m ∧
      (∀ id ∈ (total entries).owners, final.released.toList.count id = 1) ∧
      (∀ key ∈ (total entries).handles, final.hostReleased.toList.count key = 1) ∧
      final.held + (total entries).capacity = m.held := by
  obtain ⟨message, step⟩ := fault_inventory p policy f stack m fault held
  exact ⟨message, _, step, rfl, sep.returned⟩

/-- Subtracting the backing capacity commutes with each child's release. The
    Reference records ordered owner/handle receipts and one total of live capacity. -/
private theorem release_capacity (v : Value) (m : Memory) (cap : Nat) :
    release v {m with held := m.held - cap} =
      {release v m with held := (release v m).held - cap} := by
  obtain ⟨t, account⟩ := inventory_exists v
  simp only [release_inventory account, Inventory.apply, Nat.sub_sub]
  rw [Nat.add_comm cap t.capacity]

private theorem children_capacity (vs : List Value) (m : Memory) (cap : Nat) :
    vs.foldr release {m with held := m.held - cap} =
      {vs.foldr release m with held := (vs.foldr release m).held - cap} := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [List.foldr_cons, ih, release_capacity]

private theorem close_after_children (v : Value) (m : Memory) :
    release v m = (localInventory v).apply ((children v).foldr release m) := by
  rw [release_children v m]
  cases v <;> simp [children, localInventory, Inventory.apply, children_capacity]
  case buffer cap cells => simpa only [Array.foldr_toList] using children_capacity cells.toList m cap

/-- An entry visits the live children in reverse order. A close releases the
    node itself after its children and before the caller's next pending item. -/
inductive WorkItem where
  | visit (v : Value)
  | close (v : Value)

/-- Reference memory after completing a pending sequence. -/
def finishWork (xs : List WorkItem) (m : Memory) :=
  xs.foldl (fun state task => match task with
    | .visit v => release v state
    | .close v => (localInventory v).apply state) m

inductive Visits : List WorkItem → Memory → List WorkItem → Memory → Prop where
  | stop (pending : List WorkItem) (m : Memory) : Visits pending m pending m
  | enter (v : Value) (rest : List WorkItem) (m : Memory)
      (later : Visits ((children v).reverse.map .visit ++ .close v :: rest) m pending after) :
      Visits (.visit v :: rest) m pending after
  | close (v : Value) (rest : List WorkItem) (m : Memory)
      (later : Visits rest ((localInventory v).apply m) pending after) :
      Visits (.close v :: rest) m pending after

private theorem Visits.follow (a : Visits xs m ys n) (b : Visits ys n zs o) :
    Visits xs m zs o := by
  induction a with
  | stop => exact b
  | enter v rest m _ ih => exact .enter v rest m (ih b)
  | close v rest m _ ih => exact .close v rest m (ih b)

/-- At every visited frontier, completing the remaining work yields the
    original Reference memory, including ordered receipts and capacity. -/
theorem visits_preserve (walk : Visits xs m ys n) : finishWork xs m = finishWork ys n := by
  induction walk with
  | stop => rfl
  | close _ _ _ _ ih => exact ih
  | enter v rest m _ ih =>
    rw [← ih]
    simp only [finishWork, List.foldl_cons, List.foldl_append, List.foldl_map, List.foldl_reverse]
    rw [close_after_children v m]

private theorem visit_many (xs : List Value)
    (each : ∀ v ∈ xs, ∀ rest m, Visits (.visit v :: rest) m rest (release v m)) (rest : List WorkItem) (m : Memory) :
    Visits (xs.map .visit ++ rest) m rest (xs.foldl (fun state v => release v state) m) := by
  induction xs generalizing m with
  | nil => exact .stop rest m
  | cons head tail ih =>
    exact (each head (by simp) (tail.map .visit ++ rest) m).follow
      (ih (fun v h => each v (List.mem_cons_of_mem _ h)) (release head m))

/-- Every finite Reference value finishes before the caller's pending suffix,
    with exactly the memory produced by recursive release. -/
theorem visits_value (v : Value) (rest : List WorkItem) (m : Memory) :
    Visits (.visit v :: rest) m rest (release v m) := by
  obtain ⟨inventory, account⟩ := inventory_exists v
  induction account generalizing rest m with
  | node v entries order _ ih =>
    apply Visits.enter
    have done := visit_many (children v).reverse (fun x h => by
      have member : x ∈ entries.map Prod.fst := by
        rw [order]
        exact List.mem_reverse.mp h
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp member
      exact ih e he) (.close v :: rest) m
    have closed := done.follow (.close v rest _ (.stop _ _))
    simpa only [List.foldl_reverse, close_after_children v m] using closed

end Vive.Core.Reference.Destruction
