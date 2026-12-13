-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Elaboration.CallStages

/-! Storage of ordered call operands. New descriptors and discarded
    outputs live after the frame in which the operands were resolved. -/
namespace Vive.Core.Check.Elaboration.Materialization
open Result

/-- Direct arguments retain the slot and window. Temporary slots pass
    whole descriptors or retain the supplied projection on a loan. -/
inductive Placement (base size : Nat) : Operand → Nat × Option CallWindow → Prop
  | direct : Placement base size (.place name i w) (i,projection w stride)
  | whole (lower : base ≤ j) (upper : j < size) : Placement base size op (j,none)
  | loan (lower : base ≤ j) (upper : j < size) : Placement base size (.place name i w) (j,projection w stride)

private theorem Placement.extend (p : Placement base n op x) (le : n ≤ m) : Placement base m op x := by
  cases p with
  | direct => exact .direct
  | whole lo hi => exact .whole lo (Nat.lt_of_lt_of_le hi le)
  | loan lo hi => exact .loan lo (Nat.lt_of_lt_of_le hi le)

/-- One physical argument per paired operand and formal. -/
inductive Layout (base size : Nat) : List (Operand × Slot) → List (Nat × Option CallWindow) → Prop
  | nil : Layout base size [] []
  | cons (placed : Placement base size op x) (rest : Layout base size more xs) :
      Layout base size ((op,formal)::more) (x::xs)

/-- An argument inside the original frame names exactly the supplied
    slot and window at that formal position. -/
theorem Layout.original {pos : Nat} (h : Layout base size pairs xs) (inside : i < base)
    (got : xs[pos]? = some (i,w)) : ∃ name formal original stride,
      pairs[pos]? = some (.place name i original,formal) ∧ w = projection original stride := by
  induction h generalizing pos with
  | nil => simp at got
  | cons placed _ ih =>
    cases pos with
    | succ j => exact ih (pos:=j) got
    | zero =>
      cases Option.some.inj got
      cases placed with
      | direct => exact ⟨_,_,_,_,rfl,rfl⟩
      | whole lo _ | loan lo _ => omega

private def plain (xs : List Slot) := ∀ s ∈ xs, s.placeHome = none

/-- The shared loan table can address only the new slots. -/
structure Suffix (base now : Array Slot) (m : CallLoans) : Prop where
  shape : ∃ xs, now.toList = base.toList ++ xs ∧ plain xs
  bounds : ∀ (k : LoanKey) (j : Nat), m[k]? = some j → base.size ≤ j ∧ j < now.size

private theorem Suffix.initial (xs : Array Slot) : Suffix xs xs {} :=
  ⟨⟨[],by simp,by simp [plain]⟩,by simp⟩

theorem Suffix.size (ok : Suffix base now m) : base.size ≤ now.size := by
  obtain ⟨_,eq,_⟩ := ok.shape
  simpa only [←Array.length_toList,eq,List.length_append] using Nat.le_add_right base.toList.length _

private theorem Suffix.next (ok : Suffix base now m) (k : LoanKey) :
    base.size ≤ m.getD k now.size ∧ m.getD k now.size ≤ now.size := by
  rw [Std.HashMap.getD_eq_getD_getElem?]
  cases eq : m[k]?
  · exact ⟨ok.size,Nat.le_refl _⟩
  obtain ⟨lo,hi⟩ := ok.bounds _ _ eq
  exact ⟨lo,Nat.le_of_lt hi⟩

private theorem Suffix.record (ok : Suffix base now m) (k : LoanKey) (lo : base.size ≤ i) (hi : i < now.size) :
    Suffix base now (m.insert k i) := by
  refine ⟨ok.shape,fun j n h => ?_⟩
  rw [Std.HashMap.getElem?_insert] at h
  split at h
  · cases h; exact ⟨lo,hi⟩
  exact ok.bounds _ _ h

private theorem Suffix.push (ok : Suffix base now m) (s : Slot) (none_ : s.placeHome = none) :
    Suffix base (now.push s) m := by
  obtain ⟨xs,eq,plain_⟩ := ok.shape
  refine ⟨⟨xs ++ [s],by simp [eq],List.forall_mem_append.mpr ⟨plain_,by simp [none_]⟩⟩,fun _ _ h => ?_⟩
  obtain ⟨lo,hi⟩ := ok.bounds _ _ h
  exact ⟨lo,by simpa using Nat.lt_succ_of_lt hi⟩

private theorem tail_modify (xs ys : List α) (i : Nat) (f : α → α) (after : xs.length ≤ i) :
    (xs ++ ys).modify i f = xs ++ ys.modify (i - xs.length) f := by
  rw [←List.take_append_drop xs.length ((xs ++ ys).modify i f),List.take_modify,
    List.drop_modify_of_ge _ _ _ _ after,List.take_left,List.drop_left,List.modify_eq_self after]

private def upgradeTo (ty : Ty) (s : Slot) := {s with ty}

private theorem upgrade_plain (ok : plain xs) (i : Nat) : plain (xs.modify i (upgradeTo ty)) := by
  have eq := SlotNames.projected_modify xs.toArray i (upgradeTo ty) Slot.placeHome (fun _ => rfl)
  simp only [Array.toList_modify,List.toList_toArray] at eq
  have same : ∀ home ∈ xs.map Slot.placeHome, home = none := List.forall_mem_map.mpr ok
  rw [←eq] at same
  exact List.forall_mem_map.mp same

private theorem Suffix.upgrade (ok : Suffix base now m) (i : LoanKey) :
    Suffix base (now.modify (m.getD i now.size) (upgradeTo ty)) m := by
  obtain ⟨xs,eq,plain_⟩ := ok.shape
  have bound : base.toList.length ≤ m.getD i now.size := by simpa only [Array.length_toList] using (ok.next i).1
  refine ⟨⟨xs.modify (m.getD i now.size - base.toList.length) (upgradeTo ty),?_,upgrade_plain plain_ _⟩,fun _ _ h => by simpa using ok.bounds _ _ h⟩
  rw [Array.toList_modify,eq,tail_modify _ _ _ _ bound]

/-- Issuing an argument leaves earlier instructions and bindings intact. -/
structure Frame (b : Builder) (st : CallArgs) : Prop extends Retained b st.builder where
  slots : Suffix b.slots st.builder.slots st.loans

private theorem issue (base_ : Frame b args) (op : Operand) (mode : op.Storage) :
    let next := args.issue line pc edge pos op mode
    Frame b next ∧ args.builder.slots.size ≤ next.builder.slots.size ∧
      ∃ x, next.actuals = args.actuals.push x ∧ Placement b.slots.size next.builder.slots.size op x := by
  obtain ⟨⟨a,p,l,c⟩,s⟩ := base_
  cases op
  case' place => cases mode
  all_goals dsimp only [CallArgs.issue,CallArgs.unused,CallArgs.push]
  case discard | shadow =>
    exact ⟨⟨⟨a,p,l,c⟩,s.push _ rfl⟩,by simp [Builder.push,PlaceOperands.Builder.push],_,rfl,
      .whole s.size (by simp [Builder.push,PlaceOperands.Builder.push])⟩
  case direct => exact ⟨⟨⟨a,p,l,c⟩,s⟩,Nat.le_refl _,_,rfl,.direct⟩
  case range =>
    refine ⟨⟨⟨a,p,l,c⟩,?_⟩,?_,_,rfl,.whole ?_ (by simp)⟩
    · apply Suffix.push _ _ rfl
      split <;> first | exact s | exact s.push _ rfl
    · rw [Array.size_push]
      split <;> simp [PlaceOperands.Builder.lend,PlaceOperands.Builder.push] <;> omega
    · have := s.size
      split <;> simp [PlaceOperands.Builder.lend,PlaceOperands.Builder.push] <;> omega
  case loan n i w src ty kind stride =>
    obtain ⟨lo,hi⟩ := s.next (i,kind.getD .bytes)
    split
    · have lt := Nat.lt_succ_of_le hi
      exact ⟨⟨⟨a,p,l,c⟩,(s.push _ rfl).record _ lo (by simpa using lt)⟩,
        by simp [PlaceOperands.Builder.lend,PlaceOperands.Builder.push],_,rfl,
        .loan lo (by simpa [PlaceOperands.Builder.lend,PlaceOperands.Builder.push] using lt)⟩
    · rename_i diff
      have lt : args.loans.getD (i,kind.getD .bytes) args.builder.slots.size < args.builder.slots.size :=
        Nat.lt_of_le_of_ne hi (by simpa only [beq_iff_eq] using diff)
      split
      · exact ⟨⟨⟨a,p,l,c⟩,s.upgrade _⟩,by simp [Builder.modify],_,rfl,.loan lo (by simpa [Builder.modify] using lt)⟩
      · exact ⟨⟨⟨a,p,l,c⟩,s⟩,Nat.le_refl _,_,rfl,.loan lo lt⟩

private theorem collect {step : (Operand × Slot) × Nat → CallArgs → Result (ForInStep CallArgs)}
    (current : Frame b start) (run : forIn (pairs.zipIdx pos) start step = .ok out)
    (issued : ∀ op f i st v, step ((op,f),i) st = .ok v → ∃ mode, v = .yield (st.issue line pc edge i op mode)) :
    Frame b out ∧ start.builder.slots.size ≤ out.builder.slots.size ∧
      ∃ xs, out.actuals.toList = start.actuals.toList ++ xs ∧ Layout b.slots.size out.builder.slots.size pairs xs := by
  induction pairs generalizing start pos with
  | nil => cases run; exact ⟨current,Nat.le_refl _,[],by simp,.nil⟩
  | cons head rest ih =>
    obtain ⟨op,f⟩ := head
    rw [List.zipIdx_cons,List.forIn_cons] at run
    obtain ⟨_,made,rest⟩ := bind_ok run
    obtain ⟨mode,rfl⟩ := issued op f pos start _ made
    obtain ⟨next,greater,x,added,at_⟩ := issue (line:=line) (pc:=pc) (edge:=edge) (pos:=pos) current op mode
    obtain ⟨last,le,xs,eq,more⟩ := ih next rest
    exact ⟨last,Nat.le_trans greater le,x::xs,by rw [eq,added]; simp,.cons (at_.extend le) more⟩

/-- Describe every argument of a successful materialization in its final
    caller frame. The decision algorithm can only select typed storage. -/
theorem layout (ok : materializeArgs rs callee name ts site pc edge b operands = .ok filled) :
    Frame b filled ∧ Layout b.slots.size filled.builder.slots.size (operands.zip callee.args) filled.actuals.toList := by
  simp only [materializeArgs,Vive.Analysis.Indexed.foldPairsM,bind_assoc,pure_bind] at ok
  have init : Frame b {builder := b} := ⟨⟨rfl,rfl,rfl,rfl⟩,Suffix.initial _⟩
  obtain ⟨last,_,xs,eq,placed⟩ := collect (line:=site) (pc:=pc) (edge:=edge) init ok (by
    intro op formal pos args v run
    obtain ⟨mode,_,done⟩ := bind_ok run
    exact ⟨mode,(Except.ok.inj done).symm⟩)
  change filled.actuals.toList = xs at eq
  exact ⟨last,eq.symm ▸ placed⟩

end Vive.Core.Check.Elaboration.Materialization
