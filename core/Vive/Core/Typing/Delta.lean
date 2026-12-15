-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Frame
import Vive.Core.IR.Traversal
import Vive.Core.IR.ReadMap

/-! Interpret the roles of an instruction as a list of frame writes.
    The word operands play no part in the list. -/
namespace Vive.Core.Typing

def editing (w : Nat → SlotState) (t : SlotState) : IR.Role → Nat → Option (Nat × SlotState)
  | .write,i => some (i,w i)
  | .take,i => some (i,t)
  | .clear,i => some (i,.vacant)
  | _,_ => none

def changes (op : Op) (w : Nat → SlotState) (t : SlotState) :=
  op.foldOperands [] (fun xs role i => (editing w t role i).toList ++ xs) fun xs _ => xs

theorem changes_roles (op : Op) (w : Nat → SlotState) (t : SlotState) :
    changes op w t = (operands op).1.filterMap fun (role,i) => editing w t role i := by
  let index := fun (r : List (IR.Role × Nat) × List Nat) => r.1.filterMap fun (role,i) => editing w t role i
  unfold changes operands
  apply Operation.foldOperands_rel op (fun x y => x = index y)
  · rfl
  · intro role i x y eq
    simp only [index,List.filterMap_cons,eq]
    cases editing w t role i <;> rfl
  intro arg x y eq
  cases arg <;> exact eq

theorem write_edit (h : (.write,i) ∈ (operands op).1) : (i,.live) ∈ changes op (fun _ => .live) .vacant := by
  rw [changes_roles]
  exact List.mem_filterMap.mpr ⟨_,h,rfl⟩

theorem take_edit (h : (.take,i) ∈ (operands op).1) : (i,.maybeScalar) ∈ changes op (fun _ => .live) .maybeScalar := by
  rw [changes_roles]
  exact List.mem_filterMap.mpr ⟨_,h,rfl⟩

theorem single_write {i j : Nat} (hit : (i,SlotState.live) ∈ [(j,SlotState.live)]) : i = j :=
  (Prod.mk.inj (List.mem_singleton.mp hit)).1

def edits (op : Op) := !(op matches .call .. | .restore .. | .bank .cleanup)

theorem updates_roles (regular : edits op) :
    updates g f op ok = if ok then changes op (writeState g op) (takeState g f op) else [] := by
  rw [changes_roles]
  unfold updates
  split <;> try contradiction
  cases ok <;> try rfl
  simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
  congr 1
  funext p
  obtain ⟨role,i⟩ := p
  cases role <;> rfl

def applyChanges (f : Frame) (xs : List (Nat × SlotState)) :=
  xs.foldl (fun a (i,v) => a.setIfInBounds i v) f

theorem result_edits (regular : edits op) :
    result g f op true = applyChanges f (changes op (writeState g op) (takeState g f op)) := by
  unfold result
  rw [updates_roles regular]
  rfl

theorem refusal_edits (regular : edits op) : result g f op false = f := by
  unfold result
  rw [updates_roles regular]
  rfl

private abbrev Edit := List (Nat × SlotState)

private def record (w : Nat → SlotState) (t : SlotState) (role : IR.Role) (i : Nat) : StateM Edit Nat :=
  fun xs => (i, (editing w t role i).toList ++ xs)

private theorem traversal : changes op w t = ((op.traverse (record w t) pure).run []).2 := rfl

private theorem many (xs : List Nat) (role : IR.Role) (start : Edit) :
    ((xs.mapM (record w t role)).run start) = (xs,xs.reverse.filterMap (editing w t role) ++ start) := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons]
    let v := (xs.mapM (record w t role)).run ((editing w t role x).toList ++ start)
    change (x :: v.1,v.2) = _
    dsimp only [v]
    rw [ih]
    simp only [List.reverse_cons,List.filterMap_append,List.append_assoc]
    cases eq : editing w t role x <;> simp [eq]

private theorem runBind (a : StateM Edit α) (f : α → StateM Edit β) (b : Edit) :
    (a >>= f).run b = (f (a.run b).1).run (a.run b).2 := rfl

private theorem runMap (a : StateM Edit α) (f : α → β) (b : Edit) :
    (f <$> a).run b = (f (a.run b).1,(a.run b).2) := rfl

private theorem runPure (a : α) (b : Edit) : (pure a : StateM Edit α).run b = (a,b) := rfl

private theorem runRecord (w t role k b) : (record w t role k).run b = (k,(editing w t role k).toList ++ b) := rfl

private theorem pureList (xs : List α) : (xs.mapM pure : StateM Edit (List α)) = pure xs := by
  simpa using List.mapM_pure (m := StateM Edit) (l := xs) (f := id)

private theorem pureOption (x : Option α) : (x.mapM pure : StateM Edit (Option α)) = pure x := by
  cases x <;> rfl

def group (xs : List Nat) (w : Nat → SlotState) := xs.reverse.map fun i => (i,w i)

private theorem write_group (xs : List Nat) :
    xs.reverse.filterMap (editing w t .write) = group xs w := by
  change xs.reverse.filterMap (some ∘ fun i => (i,w i)) = _
  simp [group]

private theorem take_group (xs : List Nat) :
    xs.reverse.filterMap (editing w t .take) = group xs (fun _ => t) := by
  change xs.reverse.filterMap (some ∘ fun i => (i,t)) = _
  simp [group]

private theorem clear_group (xs : List Nat) :
    xs.reverse.filterMap (editing w t .clear) = group xs (fun _ => .vacant) := by
  change xs.reverse.filterMap (some ∘ fun i => (i,SlotState.vacant)) = _
  simp [group]

private theorem actual_group (xs : List Nat) : xs.reverse.filterMap (editing w t .actual) = [] := by
  simp [editing]

macro "delta_facts" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp [-List.filterMap_reverse,traversal,Operation.traverse,ScalarOp.traverse,runBind,runMap,runPure,runRecord,OpenArg.reads_state,many,pureList,pureOption,
    write_group,take_group,clear_group,actual_group,editing] $[$loc]?)

@[simp] theorem changes_endLoans : changes (.endLoans xs) w t = group xs (fun _ => .vacant) := by delta_facts

@[simp] theorem changes_inject : changes (.inject d n xs) w t = group xs (fun _ => t) ++ [(d,w d)] := by delta_facts

@[simp] theorem changes_pack : changes (.pack d xs) w t = group xs (fun _ => t) ++ [(d,w d)] := by delta_facts

@[simp] theorem changes_unpack : changes (.unpack a xs) w t = group xs w ++ [(a,t)] := by delta_facts

@[simp] theorem changes_caseOf :
    changes (.caseOf a n xs loan) w t = group xs w ++ if loan then [] else [(a,t)] := by
  cases loan <;> delta_facts

theorem changes_get : changes (.host (.get d a i)) w t = [(d,w d)] := rfl

@[simp] theorem changes_table : changes (.host (.table d h rows)) w t = [(d,w d)] := by delta_facts

@[simp] theorem changes_fromWords : changes (.fromWords d xs) w t = [(d,w d)] := by delta_facts

@[simp] theorem changes_openScalar : changes (.openScalar d fn xs) w t = [(d,w d)] := by delta_facts

@[simp] theorem changes_call : changes (.call n ts xs windows) w t = [] := by delta_facts

@[simp] theorem changes_scalar : changes (.scalar d expr) w t = [(d,w d)] := by
  cases expr <;> delta_facts

@[simp] theorem changes_window : changes (.openWindow win) w t = [(win.dst,w win.dst)] := by
  cases win; rename_i d src first size extra
  cases extra <;> delta_facts <;> rfl

@[simp] theorem map_places (h : role ≠ IR.Role.read) (r : ReadMap) (xs : List Nat) :
    xs.map (r.operand role) = xs := by
  apply List.map_id''
  cases role <;> first | contradiction | intro; rfl

theorem changes_remap (map : ReadMap) (op : Op) : changes (map.operation op) w t = changes op w t := by
  cases op
  case' destination o | object o | host o | protocol o | bank o => cases o
  case restore _ _ _ _ edit => cases edit <;> rfl
  case borrow _ _ path => obtain ⟨edit,_⟩ := path; cases edit <;> rfl
  case' openWindow win => cases win; rename_i d src first size extra; cases extra
  case' caseOf _ _ _ loan => cases loan
  case fillRange _ first _ _ => cases first <;> rfl
  all_goals first
    | rfl
    | simp [ReadMap.operation,Operation.mapOperands,ReadMap.operand,Operation.traverse,Id.run,List.mapM_id,List.map_id_fun]
  all_goals rw [map_places] <;> intro h <;> cases h

end Vive.Core.Typing
