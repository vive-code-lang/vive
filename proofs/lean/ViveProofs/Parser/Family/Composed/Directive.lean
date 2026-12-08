-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Instances
import ViveProofs.Parser.Family.Directive.Head
import ViveProofs.Text.Prefix

/-! A nested directive is recognized in the original, unmasked
    template at its own margin, before substituting the enclosing
    bindings. Composition requires a witness at a real row. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (StaticBlock FamilyBody DeclarationFamilies ExpandedRow)
open Vive.Surface.Frame.FamilyOutput (Buffer)
open Vive.Surface.Frame.Substitution renaming Bindings → ScopeMap
namespace Composed
open Vive.Surface.Frame.FamilyDirective (starts applies control)
open Vive.Surface.Frame.FamilyAssembly (hasSelectors)
open Vive.Surface.Frame.FamilyOutput (directive composed)
open Text (width window Suffix)

def margin (body : FamilyBody) (mask : Nat → Bool) (i : Nat) :=
  if mask (body.first+i+1) then [] else body.rows[i]!.toList.drop body.indent

def Apply (body : FamilyBody) (mask : Nat → Bool) (i : Nat) := Directive.Applies (margin body mask i) []
def Select (body : FamilyBody) (mask : Nat → Bool) (i : Nat) := Directive.Control (margin body mask i) []

private theorem offset (s : String) (n : Nat) :
    let i := width (s.toList.take n)
    let xs := s.toList.drop n
    Suffix s i (xs ++ []) ∧ s.toSubstring.drop n = window s i xs := by
  have h : Suffix s (width (s.toList.take n)) (s.toList.drop n ++ []) := ⟨_,by simp,rfl⟩
  refine ⟨h,?_⟩
  have start : 0 + s.toSubstring.nextn n ⟨0⟩ = (⟨width (s.toList.take n)⟩ : String.Pos) := by
    rw [(Suffix.start s).taken]; apply String.Pos.ext
    simp
  have stop : s.endPos = ⟨width (s.toList.take n) + width (s.toList.drop n)⟩ := by
    apply String.Pos.ext
    simpa [String.endPos] using h.size
  change ⟨s,0 + s.toSubstring.nextn n ⟨0⟩,s.endPos⟩ = window s _ _
  rw [start,stop]
  rfl

private theorem margin_eq (body mask i) :
    ∃ s pos, Suffix s pos (margin body mask i ++ []) ∧ directive body mask i = window s pos (margin body mask i) := by
  unfold margin directive
  split
  · exact ⟨"",0,Suffix.start "",rfl⟩
  · exact ⟨_,_,offset _ _⟩

theorem start_iff : starts (directive body mask i) key ↔ Directive.Starts (margin body mask i) key := by
  obtain ⟨_,_,h,eq⟩ := margin_eq body mask i
  rw [eq]
  exact Directive.starts_iff h

theorem apply_iff : applies (directive body mask i) ↔ Apply body mask i := by
  obtain ⟨_,_,h,eq⟩ := margin_eq body mask i
  rw [eq]
  exact Directive.applies_iff h

theorem select_iff : control (directive body mask i) ↔ Select body mask i := by
  obtain ⟨_,_,h,eq⟩ := margin_eq body mask i
  rw [eq]
  exact Directive.control_iff h

private abbrev Flag := MProd (Option Bool) PUnit
private def check (test : Nat → Bool) (i : Nat) (_ : Flag) : Id (ForInStep Flag) :=
  if test i then .done ⟨some true,()⟩ else .yield ⟨none,()⟩

private def yes (o : Option Bool) := match o with | none => false | some a => a

private theorem check_iff (test : Nat → Bool) (xs : List Nat) :
    yes (forIn xs (⟨none,()⟩ : Flag) (check test)).run.fst ↔ ∃ i ∈ xs, test i := by
  induction xs with
  | nil => simp [Id.run,yes]
  | cons i xs ih =>
    rw [List.forIn_cons,check]
    split <;> simp_all [Id.run,yes]

def Instructions (raw : Vive.Source.AssemblyText.Literals rows) :=
  ∃ i ∈ raw.val, control rows[i]!.toSubstring.trimLeft

theorem instructions_iff (raw : Vive.Source.AssemblyText.Literals rows) : hasSelectors raw ↔ Instructions raw := by
  let test (i : Nat) : Bool := control rows[i]!.toSubstring.trimLeft
  unfold hasSelectors Std.HashSet.any
  rw [Std.HashSet.forIn_eq_forIn_toList]
  change yes (forIn raw.val.toList (⟨none,()⟩ : Flag) (check test)).run.fst ↔ _
  simp [check_iff,test,Instructions]

def Loops (u : Vive.Surface.Frame.DeclarationFamily.Use) :=
  Instructions u.family.literal ∨ ∃ i, ∃ live : i < u.family.body.size, Directive.Control (u.family.body[i].toList.drop u.family.indent) []

theorem loops_iff : Vive.Surface.Frame.FamilyOutput.needsCollections u ↔ Loops u := by
  have rule (row : String) (n : Nat) :
      control (row.toSubstring.drop n) ↔ Directive.Control (row.toList.drop n) [] := by
    obtain ⟨suffix,eq⟩ := offset row n
    rw [eq]
    exact Directive.control_iff suffix
  simp only [Vive.Surface.Frame.FamilyOutput.needsCollections,Loops,Bool.or_eq_true,instructions_iff,Array.any_eq_true,rule]

def Needed (mask : Nat → Bool) (b : StaticBlock) :=
  Instructions b.body.literal ∨ ∃ i, i < b.body.rows.size ∧ (Apply b.body mask i ∨ Select b.body mask i)

theorem needed_iff : composed mask b ↔ Needed mask b := by
  let test i := applies (directive b.body mask i) || control (directive b.body mask i)
  let n := b.body.rows.size
  unfold composed Needed
  rw [Bool.or_eq_true,instructions_iff]
  apply or_congr_right
  rw [Std.Range.forIn_eq_forIn_range']
  simp only [Std.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  change yes (forIn (List.range' 0 n) (⟨none,()⟩ : Flag) (check test)).run.fst ↔ _
  rw [check_iff]
  simp [Needed,n,test,apply_iff,select_iff,←List.range_eq_range']

end Composed

end ViveProofs.Parser.Family
