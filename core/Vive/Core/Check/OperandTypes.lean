-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Operands
import Vive.Core.IR.Traversal
import Vive.Core.Result
import Std.Data.HashMap.Lemmas

/-! Resolution uses a single index over the lexical slots. A resolved
    name identifies its first declaration. Operand tests give the
    index bound and the type at its eventual physical position. -/
namespace Vive.Core.Check

private theorem lookup (xs : List String) (i : Nat) (w : String) :
    (xs.zipIdx i).lookup w = (xs.findIdx? (· == w)).map (i + ·) := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    rw [List.zipIdx_cons,List.lookup,ih,List.findIdx?_cons]
    by_cases h : x = w
    · simp [h]
    · cases xs.findIdx? (· == w) <;> simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)] <;> omega

namespace SlotNames

/-- An evolving frame resolves the first slot with the requested name. -/
theorem position_eq (names : SlotNames slots) (name : String) :
    names.val[name]? = slots.toList.findIdx? (·.name == name) := by
  rw [names.property,build,first,lookup]
  simp [Function.comp_def]

private theorem firstSlot (xs : List Slot) (p : Slot → Bool) :
    (xs.findIdx? p).map (xs[·]!) = xs.find? p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.findIdx?_cons,List.find?_cons]
    cases p x <;> simp [Option.map_map,Function.comp_def,←ih]

theorem found_eq (t : SlotNames slots) (name : String) :
    (t.val[name]?).map (slots[·]!) = slots.find? (·.name == name) := by
  rw [position_eq,←Array.find?_toList,←firstSlot]
  simp [getElem!_def]

end SlotNames

namespace OperandScope
open Result

theorem contains_eq (d : Proc) (name : String) :
    (ofProc d).contains name = d.slots.any (·.name == name) := by
  change (SlotNames.build d.slots.toArray).contains name = _
  rw [Std.HashMap.contains_eq_isSome_getElem?]
  change ((SlotNames.ofSlots d.slots.toArray).val[name]?).isSome = _
  have eq := congrArg Option.isSome (SlotNames.found_eq (SlotNames.ofSlots d.slots.toArray) name)
  simp only [Option.isSome_map,←Array.find?_toList,List.toList_toArray] at eq
  rw [Bool.eq_iff_iff] at eq ⊢
  simpa using eq

theorem index_lookup (d : Proc) (name : String) :
    (ofProc d).index name = requireSlot name ((d.slots.map (·.name)).zipIdx.lookup name) := by
  change requireSlot name (SlotNames.add (d.slots.map (·.name)).zipIdx {})[name]? = _
  rw [SlotNames.first]
  simp

theorem index_eq (d : Proc) (name : String) :
    (ofProc d).index name = slotIndex d name := by
  rw [index_lookup,lookup,slotIndex_names]
  simp

theorem index_iff (d : Proc) (name : String) (i : Nat) :
    (ofProc d).index name = .ok i ↔ slotIndex d name = .ok i := by
  rw [index_eq]

theorem located (d : Proc) (found : (ofProc d).index name = .ok i) : ∃ slot, d.slots[i]? = some slot ∧ slot.name = name := by
  rw [index_lookup] at found
  cases hit : (d.slots.map (·.name)).zipIdx.lookup name <;> rw [hit] at found
  · contradiction
  cases Except.ok.inj found
  obtain ⟨xs,ys,eq,_⟩ := List.lookup_eq_some_iff.mp hit
  have mem : (name,i) ∈ (d.slots.map (·.name)).zipIdx := by rw [eq]; simp
  have cell := List.mem_zipIdx_iff_getElem?.mp mem
  rw [List.getElem?_map] at cell
  exact Option.map_eq_some'.mp cell

/-- The public context may expose private copies under new names,
    while preserving the indexed types and declared origins. -/
structure Matched (s : OperandScope) (g : Typing.Env) : Prop where
  index : ∀ {name i}, s.index name = .ok i → i < g.slots.size ∧ (s.slot i).name = name
  ty : ∀ i, (s.slot i).ty = g.ty i
  origins : ∀ i, (s.slot i).origins = (g.slot i).origins
  args : s.arguments = g.caller.args.length

theorem matching (width : d.slots.length = g.slots.size) (arguments : d.args.length = g.caller.args.length)
    (types : ∀ i, d.slots[i]!.ty = g.ty i) (loans : ∀ i, d.slots[i]!.origins = (g.slot i).origins) :
    Matched (ofProc d) g := by
  have same (i : Nat) : (ofProc d).slot i = d.slots[i]! := by simp [ofProc,slot,getElem!_def]
  refine ⟨?_,fun i => by rw [same,types],fun i => by rw [same,loans],arguments⟩
  intro name i hit
  obtain ⟨v,eq,named⟩ := located d hit
  have h := (List.getElem?_eq_some_iff.mp eq).1
  exact ⟨width ▸ h,by simpa [same,getElem!_def,eq] using named⟩

theorem matching_self (d : Proc) : Matched (ofProc d) (Typing.env p d plan) := by
  have same (i : Nat) : d.slots[i]! = (Typing.env p d plan).slot i := by
    cases hit : d.slots[i]? <;> simp [Typing.Env.slot,Typing.env,getElem!_def,hit]
  exact matching (by simp [Typing.env]) rfl (fun i => congrArg (fun s : Slot => s.ty) (same i)) (fun i => congrArg Slot.origins (same i))

def Typed (g : Typing.Env) (i : Nat) (t : Ty) := i < g.slots.size ∧ g.ty i = t

def Word (g : Typing.Env) : Arg → Prop
  | .reg i => Typed g i .word
  | .lit _ => True

theorem Matched.bound (m : Matched d g) (ok : d.index n = .ok i) : i < g.slots.size := (m.index ok).1

theorem Matched.expected (m : Matched d g) (ok : expectTy (d.slot i) t = .ok v) : g.ty i = t := by
  unfold expectTy at ok
  rw [m.ty] at ok
  split at ok <;> first | exact eq_of_beq (by assumption) | contradiction

theorem typed_index {d : OperandScope} (ok : d.typed n t = .ok i) : d.index n = .ok i := by
  obtain ⟨_,hit,eq⟩ := bind_ok ok
  obtain ⟨_,_,eq⟩ := bind_ok eq
  cases Except.ok.inj eq
  exact hit

theorem Matched.typed (m : Matched d g) (ok : d.typed n t = .ok i) : Typed g i t := by
  obtain ⟨_,hit,eq⟩ := bind_ok ok
  obtain ⟨_,check_,eq⟩ := bind_ok eq
  cases Except.ok.inj eq
  exact ⟨m.bound hit,m.expected check_⟩

theorem Matched.word (m : Matched d g) (ok : d.word n = .ok v) : Word g v := by
  obtain ⟨_,_,ok⟩ := bind_ok ok
  split at ok
  · cases Except.ok.inj ok; trivial
  simp only [pure_bind] at ok
  obtain ⟨_,ty,eq⟩ := bind_ok ok
  cases Except.ok.inj eq
  exact m.typed ty

theorem Matched.loan (m : Matched d g) (ok : d.loan n t = .ok i) : Typed g i t := by
  obtain ⟨_,hit,done⟩ := bind_ok ok
  split at done <;> first | contradiction | cases Except.ok.inj done; exact m.typed hit

theorem Matched.ref (m : Matched d g) (ok : d.ref n t = .ok i) : Typed g i (.ref t) := m.loan ok

/-- Traverse an ordinary operation's place and word roles in
    declaration order. Integer expressions also permit domain words. -/
def Indices (g : Typing.Env) (op : Op) :=
  op.foldOperands True (fun valid _ i => valid ∧ i < g.slots.size) (fun valid w => valid ∧ Word g w)

theorem operands (shape : Typing.Shape g op) (ok : Indices g op) : Typing.HasOperands g op := by
  have ready : (∀ v ∈ (Typing.operands op).1, v.2 < g.slots.size) ∧
      ∀ i ∈ (Typing.operands op).2, Typed g i .word := by
    revert ok
    apply Operation.foldOperands_rel op (fun (ok : Prop) (xs : List (IR.Role × Nat) × List Nat) =>
      ok → (∀ p ∈ xs.1, p.2 < g.slots.size) ∧ (∀ i ∈ xs.2, Typed g i .word))
    · simp
    · intro r i prev xs ih ok
      obtain ⟨a,b⟩ := ih ok.1
      exact ⟨List.forall_mem_cons.mpr ⟨ok.2,a⟩,b⟩
    · intro w prev xs ih ok
      obtain ⟨a,b⟩ := ih ok.1
      cases w
      case lit => exact ⟨a,b⟩
      case reg => exact ⟨a,List.forall_mem_cons.mpr ⟨ok.2,b⟩⟩
  exact ⟨shape,ready.1,fun i hi => ⟨(ready.2 i hi).1,.inr (ready.2 i hi).2⟩⟩

/-- The fold conjoins one bound per slot or word. Discharge those
    witnesses first and leave the operation's shape as the only goal. -/
macro "operandShape" : tactic => `(tactic| (
  apply operands
  case ok =>
    repeat' apply And.intro
    all_goals first | assumption | exact True.intro
))

theorem through {run : Result α} {next_ : α → Result β} (checked : Ensures Q run) (after : ∀ i, Q i → Ensures P (next_ i)) :
    Ensures P (run >>= next_) := by
  unfold Ensures at checked
  exact ensures_bind.mpr fun i hit => after i (checked _ hit)

theorem Matched.checkedTyped (m : Matched d g) : Ensures (fun i => Typed g i t) (d.typed n t) := by
  unfold Ensures; exact fun _ h => m.typed h

theorem Matched.checkedWord (m : Matched d g) : Ensures (Word g) (d.word n) := by
  unfold Ensures; exact fun _ h => m.word h

theorem Matched.checkedIndex (m : Matched d g) : Ensures (fun i => i < g.slots.size ∧ (d.slot i).name = n) (d.index n) := by
  unfold Ensures; exact fun _ h => m.index h

theorem Matched.checkedLoan (m : Matched d g) : Ensures (fun i => Typed g i t) (d.loan n t) := by
  unfold Ensures; exact fun _ h => m.loan h

theorem Matched.checkedRef (m : Matched d g) : Ensures (fun i => Typed g i (.ref t)) (d.ref n t) := by
  unfold Ensures; exact fun _ h => m.ref h

theorem Matched.checksType (m : Matched d g) : Ensures (fun _ => g.ty i = t) (expectTy (d.slot i) t) := by
  unfold Ensures; exact fun _ h => m.expected h

theorem Matched.refElem (m : Matched d g) : Ensures (fun t => g.ty i = .ref t) (Check.refElem d i) := by
  simp only [Check.refElem,m.ty]
  split <;> first | exact ensures_throw _ | apply (ensures_pure _).mpr; assumption

end OperandScope
end Vive.Core.Check
