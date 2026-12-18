-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Promises
import ViveProofs.Packages.Promises.Frame

/-! VC-012/020. A definition carries its public header. An explicit partial
    pin can omit names inside dependency maps. -/
namespace ViveProofs.Packages.Contracts.Template
open Lean Vive.Compiler.Package Frame

def dependencyMap (key : String) :=
  ["referencedTypes","referencedFrames"].contains key

def prior (xs ys : List (String × Value)) :=
  ys.filter fun y => (xs.map Prod.fst).contains y.1

def Saved : Value → Value → Prop
  | .object xs, .object ys => xs = prior xs ys
  | x, y => x = y

inductive Rows (R : α → α → Prop) : List α → List α → Prop where
  | nil : Rows R [] []
  | cons : R x y → Rows R xs ys → Rows R (x::xs) (y::ys)

def Field (x y : String × Value) :=
  x.1 = y.1 ∧ if dependencyMap x.1 then Saved x.2 y.2 else x.2 = y.2

def Keeps : Value → Value → Prop
  | .object xs, .object ys => Rows Field xs ys
  | _, _ => False

def body : Json → Json
  | .obj t => .obj (t.erase compare "partial")
  | j => j

def Preserved (old cur : Json) :=
  (old.getObjValAs? String "scope").toOption = some "definition" ∧
  (cur.getObjValAs? Bool "partial").toOption ≠ some true ∧
  if (old.getObjValAs? Bool "partial").toOption = some true
    then Keeps (Frame.read (body old)) (Frame.read cur)
    else Agree old cur

private theorem projected (xs ys : List (String × Json)) :
    (ys.filter fun y => (Std.HashSet.ofList (xs.map Prod.fst)).contains y.1).map entry =
      prior (xs.map entry) (ys.map entry) := by
  unfold prior
  rw [List.filter_map,List.map_map]
  have key : Prod.fst ∘ entry = Prod.fst := rfl
  rw [key]
  congr 1
  apply List.filter_congr
  intro x _
  simp [entry]

private theorem aligned {all : List α} (f : α → β) (R : β → β → Prop) (xs ys : List α)
    (test : (x : α) → x ∈ all → α → Bool) (sub : xs ⊆ all)
    (correct : ∀ x m y, test x m y ↔ R (f x) (f y)) :
    Promises.together test xs ys sub ↔ Rows R (xs.map f) (ys.map f) := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp [Promises.together]
    · exact .nil
    · intro h; cases h
  | cons x xs ih =>
    cases ys with
    | nil => simp [Promises.together]; intro h; cases h
    | cons y ys =>
      simp only [Promises.together,Bool.and_eq_true,correct,List.map_cons,ih]
      exact ⟨fun h => .cons h.1 h.2,fun h => by cases h; constructor <;> assumption⟩

private theorem equalRows : Rows Eq xs ys ↔ xs = ys := by
  constructor
  · intro h; induction h <;> simp_all
  · rintro rfl; induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons rfl ih

private theorem dependency (x y : Json) :
    Promises.Template.dependencies x y ↔ Saved (Frame.read x) (Frame.read y) := by
  cases x <;> cases y <;>
    simp only [Promises.Template.dependencies,Frame.same_iff,Frame.read,Frame.object,Saved]
  case obj.obj a b =>
    rw [←projected,←equalRows]
    exact aligned _ _ _ _ _ _ fun r _ s => by simp [entry,Frame.same_iff]

private theorem kept (x y : Json) : Promises.Template.keeps x y ↔ Keeps (Frame.read x) (Frame.read y) := by
  cases x <;> cases y <;>
    simp only [Promises.Template.keeps,Frame.read,Frame.object,Keeps,Bool.false_eq_true]
  case obj.obj a b =>
    apply aligned
    intro r _ s
    simp only [Field,entry,Bool.and_eq_true,beq_iff_eq,Promises.Template.dependencyMap,dependencyMap]
    split <;> simp [dependency,Frame.same_iff]

private theorem marker (j : Json) :
    Promises.Template.partial? j =
      if (j.getObjValAs? Bool "partial").toOption = some true then some (body j) else none := by
  cases j <;> try rfl
  rename_i t
  by_cases h : ((Json.obj t).getObjValAs? Bool "partial").toOption = some true <;>
    simp [Promises.Template.partial?,body,guard,h]

theorem compared (x y : Json) :
    Promises.Template.hasScope x ∧ Promises.Template.accepts x y ↔ Preserved x y := by
  unfold Promises.Template.hasScope Promises.Template.accepts Preserved
  rw [marker,marker]
  by_cases h : (x.getObjValAs? Bool "partial").toOption = some true <;>
    by_cases g : (y.getObjValAs? Bool "partial").toOption = some true <;>
      simp [h,g,kept,Frame.same_iff,Agree]

theorem Preserved.trans (a : Preserved x y) (b : Preserved y z) : Preserved x z := by
  have mid := b.2.2
  rw [if_neg a.2.1] at mid
  refine ⟨a.1,b.2.1,?_⟩
  unfold Agree at *
  rw [←mid]
  exact a.2.2

end ViveProofs.Packages.Contracts.Template
