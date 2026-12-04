import Vive.Core.Reference.Machine

/-! The owning leaves of a reference value determine the complete effect of its
    disposal. The two audit streams in Memory record their orders separately. -/
namespace Vive.Core.Reference.Destruction

structure Inventory where
  owners : List Nat := []
  handles : List (String × Nat) := []
  capacity : Nat := 0
  deriving Inhabited

def Inventory.followedBy (a b : Inventory) : Inventory :=
  ⟨a.owners ++ b.owners, a.handles ++ b.handles, a.capacity + b.capacity⟩

def Inventory.apply (t : Inventory) (m : Memory) : Memory :=
  { m with released := m.released ++ t.owners.toArray,
           hostReleased := m.hostReleased ++ t.handles.toArray, held := m.held - t.capacity }

private theorem apply_followedBy (a b : Inventory) (m : Memory) :
    (a.followedBy b).apply m = b.apply (a.apply m) := by
  simp [Inventory.followedBy, Inventory.apply, Array.append_assoc, Nat.sub_sub]

def children : Value → List Value
  | .record fields => fields
  | .buffer _ live => live.toList
  | .compact _ cursor => cursor.contents
  | .indexed _ cells => cells.toList.filterMap id
  | _ => []

def localInventory : Value → Inventory
  | .owner id words => ⟨[id], [], words.size⟩
  | .opaque family token => ⟨[], [(family, token)], 0⟩
  | .buffer cap _ | .compact cap _ => ⟨[], [], cap⟩
  | .indexed _ cells => ⟨[], [], cells.size⟩
  | _ => {}

def collect (entries : List (Value × Inventory)) (own : Inventory) :=
  entries.foldr (fun e tail => tail.followedBy e.2) own

/-- Each owning child contributes once, in reverse field or index order.
    References, slices, and vacant indexed cells contribute no owned child. -/
inductive Holds : Value → Inventory → Prop where
  | node (v : Value) (entries : List (Value × Inventory))
      (order : entries.map Prod.fst = children v) (each : ∀ e ∈ entries, Holds e.1 e.2) :
      Holds v (collect entries (localInventory v))

/-- Borrowing bytes gives a descriptor no owning storage ID, handle or capacity. -/
theorem byte_view_empty {view : ByteView} (account : Holds (.byteView view) t) : t = {} := by
  cases account with
  | node _ entries order _ =>
    have empty : entries = [] := by simpa [children] using order
    subst entries
    rfl

private theorem fold_optional (xs : List (Option Value)) (m : Memory) :
    xs.foldr (fun slot state => match slot with | none => state | some v => release v state) m =
      (xs.filterMap id).foldr release m := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [ih]

private theorem release_children (v : Value) (m : Memory) :
    release v m = (children v).foldr release ((localInventory v).apply m) := by
  rw [release.eq_def]
  cases v <;> simp [children, localInventory, Inventory.apply] <;> try rfl
  case indexed n cells =>
    let step (slot : Option Value) (state : Memory) :=
      match slot with | none => state | some x => release x state
    let initial := { m with held := m.held - cells.size }
    calc
      _ = cells.foldr step initial := by
        apply congrArg (fun op : Option Value → Memory → Memory => cells.foldr op initial)
        funext slot state
        cases slot <;> rfl
      _ = _ := by rw [← Array.foldr_toList]; exact fold_optional _ _

private theorem collect_applies (entries : List (Value × Inventory)) (own : Inventory) (m : Memory)
    (each : ∀ e ∈ entries, ∀ state, release e.1 state = e.2.apply state) :
    entries.foldr (fun e state => release e.1 state) (own.apply m) = (collect entries own).apply m := by
  induction entries with
  | nil => rfl
  | cons head tail ih =>
    rw [List.foldr_cons, ih (fun e h => each e (List.mem_cons_of_mem _ h)), each head (by simp)]
    exact (apply_followedBy (collect tail own) head.2 m).symm

/-- This equation includes both logs, storage accounting and every untouched
    field of the reference memory. It assumes no relationship between prior memory and the value. -/
theorem release_inventory {v : Value} {t : Inventory} (h : Holds v t) (m : Memory) :
    release v m = t.apply m := by
  induction h generalizing m with
  | node v entries order _ ih =>
    rw [release_children, ← order, List.foldr_map]
    exact collect_applies entries (localInventory v) m ih

private theorem inventories (xs : List Value) (each : ∀ x ∈ xs, ∃ t, Holds x t) :
    ∃ entries : List (Value × Inventory), entries.map Prod.fst = xs ∧ ∀ e ∈ entries, Holds e.1 e.2 := by
  induction xs with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons x rest ih =>
    obtain ⟨head, hh⟩ := each x (by simp)
    obtain ⟨tail, order, ht⟩ := ih (fun y h => each y (List.mem_cons_of_mem _ h))
    refine ⟨(x, head) :: tail, by simp [order], ?_⟩
    intro e h
    rcases List.mem_cons.mp h with rfl | h
    · exact hh
    · exact ht e h

private theorem from_children (v : Value) (h : ∀ x ∈ children v, ∃ t, Holds x t) :
    ∃ t, Holds v t := by
  obtain ⟨entries, order, each⟩ := inventories _ h
  exact ⟨_, .node v entries order each⟩

/-- Holds covers every finite Reference value, including nested compactors and sparse indexed storage. -/
theorem inventory_exists (v : Value) : ∃ t, Holds v t := by
  suffices cover : ∀ x (m : Memory), ∃ t, Holds x t from cover v {}
  intro x m
  induction x, m using release.induct <;> apply from_children
  all_goals first
    | solve | simp [children]
    | rename_i ih
      exact fun x h => ih {} x (by simpa [children] using h)
    | rename_i ih
      intro x h
      obtain ⟨slot, hs, eq⟩ := List.mem_filterMap.mp h
      change slot = some x at eq
      exact ih {} (some x) (by simpa [eq] using hs) x rfl

/-- Order of live slots actually visited when unwinding these frames. -/
def unwindValues (frames : List Machine.Frame) :=
  frames.flatMap (fun frame => (frame.slots.toList.filterMap id).reverse)

def Accounts (frames : List Machine.Frame) (entries : List (Value × Inventory)) : Prop :=
  entries.map Prod.fst = unwindValues frames ∧ ∀ e ∈ entries, Holds e.1 e.2

theorem stack_accounts (frames : List Machine.Frame) : ∃ entries, Accounts frames entries :=
  inventories _ (fun v _ => inventory_exists v)

def total (entries : List (Value × Inventory)) :=
  entries.foldl (fun t e => t.followedBy e.2) ({} : Inventory)

private theorem in_order (entries : List (Value × Inventory)) (t : Inventory) (m : Memory)
    (each : ∀ e ∈ entries, Holds e.1 e.2) :
    entries.foldl (fun state e => release e.1 state) (t.apply m) =
      (entries.foldl (fun s e => s.followedBy e.2) t).apply m := by
  induction entries generalizing t with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, release_inventory (each x (by simp)), ← apply_followedBy]
    exact ih _ (fun y hy => each y (List.mem_cons_of_mem _ hy))

private def slotsRelease (f : Machine.Frame) (m : Memory) :=
  f.slots.foldr (fun slot state => slot.elim state (fun v => release v state)) m

private theorem slots_in_order (f : Machine.Frame) (m : Memory) :
    slotsRelease f m = ((f.slots.toList.filterMap id).reverse).foldl (fun s v => release v s) m := by
  rw [List.foldl_reverse, slotsRelease, ← Array.foldr_toList]
  have step : (fun (slot : Option Value) (state : Memory) => slot.elim state (fun v => release v state)) =
      (fun slot state => match slot with | none => state | some v => release v state) := by
    funext slot state
    cases slot <;> rfl
  rw [step]
  exact fold_optional _ _

private theorem frames_in_order (frames : List Machine.Frame) (m : Memory) :
    frames.foldl (fun state f => slotsRelease f state) m =
      (unwindValues frames).foldl (fun state v => release v state) m := by
  induction frames generalizing m with
  | nil => rfl
  | cons f fs ih =>
    simp only [unwindValues, List.flatMap_cons, List.foldl_append, List.foldl_cons]
    rw [ih, slots_in_order]
    rfl

/-- Unwinding these frames applies their entire destruction inventory. -/
theorem unwind_inventory {frames : List Machine.Frame} (held : Accounts frames entries) (m : Memory) :
    (unwindValues frames).foldl (fun state v => release v state) m = (total entries).apply m := by
  obtain ⟨order,each⟩ := held
  rw [←order,List.foldl_map]
  have empty : ({} : Inventory).apply m = m := by simp [Inventory.apply]
  have execution := in_order entries {} m each
  rw [empty] at execution
  exact execution

/-- A fault appends precisely the owners and host handles of the current and saved frames,
    returns the recorded capacity and preserves the rest of memory. -/
theorem fault_inventory (p : Checked) (policy : RunPolicy) (f : Machine.Frame)
    (stack : List Machine.Continuation) (m : Memory) (fault : f.proc.code[f.pc]? = some .fault)
    (held : Accounts (f :: stack.map (·.caller)) entries) :
    ∃ message, Machine.advance p policy f stack m = .ok (.stop (.fault message) ((total entries).apply m)) := by
  have actual : ∃ message, Machine.advance p policy f stack m = .ok (.stop (.fault message)
        ((f :: stack.map (·.caller)).foldl (fun state frame => slotsRelease frame state) m)) := by
    simp only [Machine.advance, fault, List.foldl_cons, List.foldl_map]
    exact ⟨_, rfl⟩
  obtain ⟨message, ran⟩ := actual
  refine ⟨message, ?_⟩
  rw [ran,frames_in_order,unwind_inventory held]

/-- Adding suspended callers to a fault preserves its diagnostic and releases
    precisely their live slots in the machine's usual destruction order. -/
theorem fault_with_callers (p : Checked) (policy : RunPolicy) (f : Machine.Frame)
    (stack extra : List Machine.Continuation) (m : Memory)
    (fault : f.proc.code[f.pc]? = some .fault)
    (step : Machine.advance p policy f stack m = .ok (.stop (.fault why) after)) :
    Machine.advance p policy f (stack ++ extra) m = .ok (.stop (.fault why)
      ((unwindValues (extra.map (·.caller))).foldl (fun state value => release value state) after)) := by
  simp only [Machine.advance,fault,pure,Except.pure] at step ⊢
  cases step
  rw [List.foldl_append, ← frames_in_order, List.foldl_map]
  rfl

/-- The starting frames own distinct identities disjoint from the old release logs,
    and their stored capacity fits in the memory they hold. -/
structure Separated (m : Memory) (t : Inventory) : Prop where
  uniqueOwners : t.owners.Nodup
  uniqueHandles : t.handles.Nodup
  liveOwners : ∀ id ∈ t.owners, id ∉ m.released.toList
  liveHandles : ∀ key ∈ t.handles, key ∉ m.hostReleased.toList
  capacity : t.capacity ≤ m.held

private theorem count_once [BEq α] [LawfulBEq α] {xs : List α} (h : xs.Nodup) (a : α) (ha : a ∈ xs) :
    xs.count a = 1 := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp ha with rfl | later
    · simp [List.count_eq_zero.mpr fresh]
    · have ne : x ≠ a := by intro eq; subst x; exact fresh later
      exact (List.count_cons_of_ne ne).trans (ih rest later)

/-- Applying a separated inventory returns every live receipt exactly once and restores
    the reservation's entire capacity. -/
theorem Separated.returned (sep : Separated m t) :
    (∀ id ∈ t.owners, (t.apply m).released.toList.count id = 1) ∧
    (∀ key ∈ t.handles, (t.apply m).hostReleased.toList.count key = 1) ∧
    (t.apply m).held + t.capacity = m.held := by
  refine ⟨?_,?_,Nat.sub_add_cancel sep.capacity⟩
  · intro id live
    simp [Inventory.apply, List.count_append, List.count_eq_zero.mpr (sep.liveOwners id live),
      count_once sep.uniqueOwners id live]
  · intro key live
    simp [Inventory.apply, List.count_append, List.count_eq_zero.mpr (sep.liveHandles key live),
      count_once sep.uniqueHandles key live]

/-- Under separate starting ownership, each initially owned identity has exactly one receipt
    at a fault. The specified capacities are returned in full. -/
theorem fault_exactly_once (p : Checked) (policy : RunPolicy) (f : Machine.Frame)
    (stack : List Machine.Continuation) (m : Memory) (fault : f.proc.code[f.pc]? = some .fault)
    (held : Accounts (f :: stack.map (·.caller)) entries) (sep : Separated m (total entries)) :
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
