-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ReadTypes
import Vive.Core.SSA.IR

/-! A value name can occur at several positions in the input frame.
    A named read can use its representative home only if the home
    has the same declared type. This also handles suppressed call edges
    on which distinct slots have the same vacant definition. -/
namespace Vive.Core.SSA

abbrev Naming := Nat → Value → Bool

def nameable (slots : Array Slot) (homes : List (Value × Nat)) (i : Nat) (v : Value) : Bool :=
  match homes.lookup v with
  | none => false
  | some j => i == j || ReadMap.typeAt slots i == ReadMap.typeAt slots j

/-- Projection overlap and exclusive read permissions are checked on
    the original operand positions, before storage selection. -/
def scopedReads (layout : Array Slot) := layout.any fun s => s.placeHome.isSome || s.ty.isExclusiveView

def explicitRead (op : Core.Op) (i : Nat) :=
  op.foldOperands false (fun seen role j => seen || ((role matches .read) && i == j)) (fun seen _ => seen)

/-- Within a physical or mutable scope, choose a new value home
    only among the reads the source permission check already covers. -/
def selectSlot (scope : Bool) (slots : Array Slot) (homes : List (Value × Nat)) (op : Core.Op) (i : Nat) (v : Value) : Bool :=
  match homes.lookup v with
  | none => false
  | some j => i == j || (ReadMap.typeAt slots i == ReadMap.typeAt slots j && (!scope || explicitRead op j))

theorem nameable_of_slot (h : selectSlot lock slots homes op i v) : nameable slots homes i v := by
  unfold selectSlot at h
  unfold nameable
  cases seen : homes.lookup v <;> simp only [seen] at h ⊢
  · contradiction
  simp only [Bool.or_eq_true,Bool.and_eq_true] at h ⊢
  exact h.imp_right And.left

def Approved (layout : Array Slot) (ins : Option Core.Instr) (r : ReadMap) :=
  match ins with
  | some (.step op ..) => scopedReads layout → ∀ i, r.slot i = i ∨ explicitRead op (r.slot i)
  | _ => True

theorem approved_slot {s : Site} (h : selectSlot true slots s.homes op i v) :
    s.homeOf v = i ∨ explicitRead op (s.homeOf v) := by
  unfold selectSlot at h
  unfold Site.homeOf
  cases seen : s.homes.lookup v <;> simp only [seen] at h ⊢
  · contradiction
  simp only [Bool.not_true,Bool.false_or,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at h
  exact h.imp Eq.symm And.right

def Binding.atHome (perm : Naming) (role : IR.Role) (b : Binding) : Binding :=
  match role,b with
  | .read,.value i (some v) .. => if perm i v then b else .place ⟨i⟩
  | _,_ => b

@[noinline] def bindWord (fixed : Array Bool) (row : Std.TreeMap Nat Value)
    (perm : Naming) : Arg → Word
  | .reg i =>
    let v := (valueIn fixed row i).getD .vacant
    if perm i v then .use v else .load ⟨i⟩
  | .lit n => .literal n

def wordHome (site : Site) (fixed : Array Bool) (row : Std.TreeMap Nat Value) (perm : Naming) (i : Nat) :=
  let v := (valueIn fixed row i).getD .vacant
  if perm i v then site.homeOf v else i

theorem Binding.original : (Binding.atHome perm role b).home = b.home := by
  unfold atHome
  split
  · split <;> rfl
  · rfl

theorem at_home {s : Site} (ok : nameable slots s.homes i v) :
    ReadMap.typeAt slots (s.homeOf v) = ReadMap.typeAt slots i := by
  unfold nameable at ok
  unfold Site.homeOf
  split at ok <;> try contradiction
  rename_i j h
  rw [h]
  rcases Bool.or_eq_true_iff.mp ok with same | match_
  · rw [eq_of_beq same]; rfl
  · exact (eq_of_beq match_).symm

theorem binding_type (s : Site) (b : Binding) :
    ReadMap.typeAt slots (s.lowerBinding .read (b.atHome (selectSlot flag slots s.homes op) .read)) =
      ReadMap.typeAt slots b.home := by
  cases b with
  | place => rfl
  | value i read _ _ =>
    cases read with
    | none => rfl
    | some v =>
      simp only [Binding.atHome]
      split
      · exact at_home (nameable_of_slot (by assumption))
      · rfl

def selectWords (active : Bool) (slots : Array Slot) (homes : List (Value × Nat)) : Naming :=
  fun i v => active && nameable slots homes i v

theorem words_type (s : Site) :
    ReadMap.Preserves slots (wordHome s fixed row (selectWords active slots s.homes)) := by
  intro i
  simp only [wordHome]
  split
  · rename_i allowed
    exact at_home (Bool.and_eq_true_iff.mp allowed).2
  · rfl

theorem word_lower (s : Site) :
    s.lowerWord ∘ bindWord fixed row perm = ReadMap.argument ⟨anySlot,wordHome s fixed row perm⟩ := by
  funext a
  cases a with
  | lit => rfl
  | reg i =>
    simp only [Function.comp_apply,bindWord,ReadMap.argument,wordHome]
    split <;> rfl

/-- The builder uses the vacant key for a slot absent from the sparse row. -/
def keyAt (fixed : Array Bool) (row : Std.TreeMap Nat Value) (i : Nat) :=
  (valueIn fixed row i).getD .vacant

def Graph.key (g : Graph) (pc : Nat) := keyAt g.fixedInputs g.values[pc]!

/-- Each entry in the site's list of homes carries its listed key. -/
def Representatives (key : Nat → Value) (homes : List (Value × Nat)) :=
  ∀ v j, (v,j) ∈ homes → key j = v

def Selects (key : Nat → Value) (homes : List (Value × Nat)) (rename : Nat → Nat) :=
  ∀ i, rename i = i ∨ homes.lookup (key i) = some (rename i)

theorem Selects.key_eq (sel : Selects key homes rename) (assigned : Representatives key homes) (i) :
    key (rename i) = key i := by
  rcases sel i with same | lookup
  · rw [same]
  obtain ⟨left,right,rfl,_⟩ := List.lookup_eq_some_iff.mp lookup
  exact assigned _ _ (List.mem_append_right left List.mem_cons_self)

theorem lookup_home {s : Site} (ok : nameable slots s.homes i v) :
    s.homes.lookup v = some (s.homeOf v) := by
  unfold nameable at ok
  unfold Site.homeOf
  split at ok <;> try contradiction
  rename_i j hit
  rw [hit]; rfl

theorem selects_word (site : Site) :
    Selects (keyAt fixed row) site.homes (wordHome site fixed row (selectWords active slots site.homes)) := by
  intro i
  simp only [wordHome]
  split
  · rename_i allowed
    exact .inr (lookup_home (Bool.and_eq_true_iff.mp allowed).2)
  exact .inl rfl

structure Selection (layout : Array Slot) (key : Nat → Value) (homes : List (Value × Nat)) (r : ReadMap) : Prop where
  typed : r.Typed layout
  assigned : Representatives key homes
  slots : Selects key homes r.slot
  words : Selects key homes r.word

def Graph.Selects (g : Graph) (slots : Array Slot) (code : Array Core.Instr) :=
  ∀ pc, ∃ r : ReadMap, Selection slots (g.key pc) ((g.sites[pc]?.map (·.homes)).getD []) r ∧
    g.frame[pc]? = code[pc]?.map r.instruction

def Graph.Assignments (g : Graph) (slots : Array Slot) (code : Array Core.Instr) :=
  ∀ pc, ∃ r : ReadMap, Selection slots (g.key pc) ((g.sites[pc]?.map (·.homes)).getD []) r ∧
    Approved slots code[pc]? r ∧ g.frame[pc]? = code[pc]?.map r.instruction

theorem Selection.identity (slots key) (h : Representatives key homes) : Selection slots key homes ⟨id,id⟩ :=
  ⟨ReadMap.Typed.identity _,h,fun _ => .inl rfl,fun _ => .inl rfl⟩

end Vive.Core.SSA
