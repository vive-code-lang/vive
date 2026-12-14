-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Instances
import ViveProofs.Parser.Family.Directive.Head
import ViveProofs.Text.Prefix

/-! A nested directive is recognized in the original, unmasked
    template at its own margin, before substituting the enclosing
    bindings. Composition requires a witness at a real row. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (StaticBlock FamilyBody DeclarationFamilies ExpandedRow)
open Vive.Surface.Frame.FamilyOutput (catalogDirective suppliedCatalog Buffer)
open Vive.Surface.Frame.Substitution renaming Bindings → ScopeMap
namespace Composed
open Vive.Surface.Frame.FamilyDirective (starts applies control)
open Vive.Surface.Frame.FamilyAssembly (leafEnd?)
open Vive.Surface.Frame.FamilyOutput (directive composed needsSelection declarationBody needsCollections)
open Text (width window Suffix)

def margin (body : FamilyBody) (mask : Nat → Bool) (i : Nat) :=
  if mask (body.first+i+1) || body.literal.val.operands.contains i then [] else body.rows[i]!.toList.drop body.indent

def Apply (body : FamilyBody) (mask : Nat → Bool) (i : Nat) := Directive.Applies (margin body mask i) []
def Select (body : FamilyBody) (mask : Nat → Bool) (i : Nat) := Directive.Control (margin body mask i) []
def grouped (body : FamilyBody) (mask : Nat → Bool) (i : Nat) :=
  Vive.Source.Bodies.isNamespace (directive body mask i)

def projected (body : FamilyBody) (mask : Nat → Bool) (i : Nat) :=
  catalogDirective (directive body mask i)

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

def afterRow (body : FamilyBody) (mask : Nat → Bool) (i : Nat) :=
  Vive.Surface.Frame.FamilyOutput.afterRow (directive body mask i) body i

theorem step_gt (live : i < body.rows.size) : i < afterRow body mask i := by
  unfold afterRow Vive.Surface.Frame.FamilyOutput.afterRow
  split
  · exact (FamilyBody.group_bounds live).1
  · omega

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

/-- The selected leaf is the same interval consumed by the declaration
    writer, including a selection in a supplied fragment body. -/
def Selected (body : FamilyBody) (mask : Nat → Bool) (applications : Bool) (bound : String → Bool) :=
  ∃ i, i < body.rows.size ∧ ((applications ∧ Apply body mask i) ∨ grouped body mask i ∨ Select body mask i ∨ projected body mask i ∨
    suppliedCatalog (directive body mask i) bound ∨
    ∃ stop, leafEnd? body.rows i (directive body mask i) = some stop)

theorem selection_iff : needsSelection body mask applications bound ↔ Selected body mask applications bound := by
  let test i := (applications && applies (directive body mask i)) || grouped body mask i ||
    control (directive body mask i) || projected body mask i ||
    suppliedCatalog (directive body mask i) bound ||
    (leafEnd? body.rows i (directive body mask i)).isSome
  let n := body.rows.size
  unfold needsSelection
  rw [Std.Range.forIn_eq_forIn_range']
  simp only [Std.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  change yes (forIn (List.range' 0 n) (⟨none,()⟩ : Flag) (check test)).run.fst ↔ _
  rw [check_iff]
  simp [Selected,n,test,apply_iff,select_iff,Option.isSome_iff_exists,or_assoc,←List.range_eq_range']

def Loops (u : Vive.Surface.Frame.DeclarationFamily.Use) :=
  Selected (declarationBody u.family) (fun _ => false) false u.bindings.contains

theorem loops_iff : needsCollections u ↔ Loops u := selection_iff

def Needed (mask : Nat → Bool) (b : StaticBlock) := Selected b.body mask true b.family.names.contains

theorem needed_iff : composed mask b ↔ Needed mask b := selection_iff

end Composed

end ViveProofs.Parser.Family
