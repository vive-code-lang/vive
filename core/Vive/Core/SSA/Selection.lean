-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Homes
import Vive.Core.IR.ReadTypes

/-! A redirected read comes from the site's home table, has the original
    type and obeys the permission for its operand role. -/
namespace Vive.Core.SSA

structure HomeChoice (slots : Array Slot) (homes : List (Value × Nat)) (locked : Bool)
    (key : Value) (i j : Nat) : Prop where
  typed : Slot.typeAt? slots j = Slot.typeAt? slots i
  selected : j = i ∨ homes.lookup key = some j
  kept : locked → j = i

theorem HomeChoice.identity : HomeChoice slots homes locked key i i := ⟨rfl,.inl rfl,fun _ => rfl⟩

theorem selected_home {site : Site} (ok : selectHome locked slots site.homes i key) :
    HomeChoice slots site.homes locked key i (site.homeOf key) := by
  unfold selectHome at ok
  cases hit : site.homes.lookup key with
  | none => simp [hit] at ok
  | some j =>
    have home : site.homeOf key = j := by unfold Site.homeOf; rw [hit]; rfl
    rw [home]
    simp only [hit,Option.any_some,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
    rcases ok with rfl | ⟨free,typed⟩
    · exact .identity
    exact ⟨typed.symm,.inr hit,by simp_all⟩

def wordHome (site : Site) (fixed : Array Bool) (row : Std.TreeMap Nat Value) (perm : Naming) (i : Nat) :=
  let v := keyAt fixed row i
  if perm i v then site.homeOf v else i

theorem Binding.original : (Binding.atHome perm role b).home = b.home := by
  unfold atHome
  split
  · split <;> rfl
  · rfl

theorem word_choice (s : Site) (i : Nat) :
    HomeChoice slots s.homes locked (keyAt fixed row i) i
      (wordHome s fixed row (selectHome locked slots s.homes) i) := by
  simp only [wordHome]
  split <;> first | exact selected_home (by assumption) | exact .identity

theorem word_lower (s : Site) :
    s.lowerWord ∘ bindWord fixed row perm = ReadMap.argument ⟨anySlot,wordHome s fixed row perm⟩ := by
  funext a
  cases a with
  | lit => rfl
  | reg i =>
    simp only [Function.comp_apply,bindWord,ReadMap.argument,wordHome]
    split <;> rfl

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
    (scopedReads slots → r.slot = id) ∧ g.frame[pc]? = code[pc]?.map r.instruction

theorem Selection.identity (slots key) (h : Representatives key homes) : Selection slots key homes ⟨id,id⟩ :=
  ⟨ReadMap.Typed.identity _,h,fun _ => .inl rfl,fun _ => .inl rfl⟩

end Vive.Core.SSA
