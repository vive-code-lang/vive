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
    ReadMap.typeAt slots (s.lowerBinding .read (b.atHome (nameable slots s.homes) .read)) =
      ReadMap.typeAt slots b.home := by
  cases b with
  | place => rfl
  | value i read _ _ =>
    cases read with
    | none => rfl
    | some v =>
      simp only [Binding.atHome]
      split
      · exact at_home (by assumption)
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

end Vive.Core.SSA
