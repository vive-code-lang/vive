-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Promises
import ViveProofs.Packages.Promises.Frame

/-! VC-012/020. A report can add dependency names. Projecting its ordered
    rows onto earlier names preserves every saved occurrence in its scope. -/
namespace ViveProofs.Packages.Contracts.Template
open Lean Vive.Compiler.Package Frame

def extensible (key : String) :=
  ["constants","columnTypes","rowTypes","referencedTypes","referencedFrames","references"].contains key

def scope (key : String) := ["selections","expansions","inputs"].contains key

def prior (name : α → String) (extra : String → Bool) (xs ys : List α) :=
  ys.filter fun y => !extra (name y) || (xs.map name).contains (name y)

def label : Value → String
  | .text name => name
  | _ => ""

def Saved : Bool → Value → Value → Prop
  | true, .array xs, .array ys => xs = prior label (fun _ => true) xs ys
  | false, .object xs, .object ys => xs = prior Prod.fst (fun _ => true) xs ys
  | _, x, y => x = y

inductive Rows (R : α → α → Prop) : List α → List α → Prop where
  | nil : Rows R [] []
  | cons : R x y → Rows R xs ys → Rows R (x::xs) (y::ys)

def Keeps : Value → Value → Prop
  | .array xs, .array ys => Rows (fun x y => x ∈ xs → Keeps x y) xs ys
  | .object xs, .object ys => Rows (fun x y => x ∈ xs → x.1 = y.1 ∧
      if extensible x.1 then Saved (x.1 == "references") x.2 y.2
      else if scope x.1 then Keeps x.2 y.2
      else x.2 = y.2) xs (prior Prod.fst extensible xs ys)
  | x, y => x = y
termination_by x => sizeOf x
decreasing_by
  · have bound := List.sizeOf_lt_of_mem ‹x ∈ xs›
    simp_wf
    omega
  · have bound := List.sizeOf_lt_of_mem ‹x ∈ xs›
    cases x
    simp_all
    omega

def Preserved (old cur : Json) := Agree old cur ∨ Keeps (Frame.read old) (Frame.read cur)

private theorem keys (k : String) : Promises.Template.additional k = extensible k := by
  apply Bool.eq_iff_iff.mpr
  simp [Promises.Template.additional,Promises.Template.dependencyMap,extensible,or_assoc]

private theorem projected (key : α → String) (name : β → String) (f : α → β)
    (eq : ∀ x, name (f x) = key x) (extra : String → Bool) (xs ys : List α) :
    (Promises.Template.project key extra xs ys).map f = prior name extra (xs.map f) (ys.map f) := by
  unfold prior Promises.Template.project
  rw [List.filter_map,List.map_map]
  have id : name ∘ f = key := funext eq
  rw [id]
  congr 1
  apply List.filter_congr
  intro x _
  simp only [Function.comp_apply,eq]
  simp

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

private theorem labels (x : Json) : label (Frame.read x) = Promises.Template.label x := by
  cases x <;> simp [label,Frame.read,Promises.Template.label]

private theorem dependency (names : Bool) (x y : Json) :
    Promises.Template.dependencies names x y ↔ Saved names (Frame.read x) (Frame.read y) := by
  cases names <;> cases x <;> cases y <;>
    simp only [Promises.Template.dependencies,Frame.same_iff,Frame.read,Frame.object,Saved]
  case false.obj.obj a b =>
    rw [←projected Prod.fst Prod.fst entry (fun _ => rfl),←equalRows]
    exact aligned _ _ _ _ _ _ fun r _ s => by simp [entry,Frame.same_iff]
  case true.arr.arr a b =>
    rw [←projected Promises.Template.label label Frame.read labels,←equalRows]
    exact aligned _ _ _ _ _ _ fun v _ w => Frame.same_iff v w

def Field (x y : String × Value) :=
  x.1 = y.1 ∧ if extensible x.1 then Saved (x.1 == "references") x.2 y.2
    else if scope x.1 then Keeps x.2 y.2 else x.2 = y.2

private theorem Rows.imp (rows : Rows R xs ys) (f : ∀ x ∈ xs, ∀ y, R x y → S x y) :
    Rows S xs ys := by
  induction rows with
  | nil => exact .nil
  | cons h tail ih => exact .cons (f _ (by simp) _ h) (ih fun x m => f x (by simp [m]))

private theorem bound (R : α → α → Prop) (xs ys : List α) :
    Rows (fun x y => x ∈ xs → R x y) xs ys ↔ Rows R xs ys :=
  ⟨fun h => h.imp fun _ m _ hit => hit m,fun h => h.imp fun _ _ _ hit _ => hit⟩

theorem arrays : Keeps (.array xs) (.array ys) ↔ Rows Keeps xs ys := by
  rw [Keeps]; exact bound _ _ _

theorem objects : Keeps (.object xs) (.object ys) ↔ Rows Field xs (prior Prod.fst extensible xs ys) := by
  rw [Keeps]; exact bound Field _ _

theorem compared (x y : Json) : Promises.Template.keeps x y ↔ Keeps (Frame.read x) (Frame.read y) := by
  cases x <;> cases y <;>
    simp only [Promises.Template.keeps,Frame.same_iff,Frame.read,Frame.object,Keeps,arrays,objects]
  case arr.arr a b =>
    exact aligned _ _ _ _ _ _ fun v _ w => compared v w
  case obj.obj a b =>
    have allowed : Promises.Template.additional = extensible := funext keys
    rw [allowed,←projected Prod.fst Prod.fst entry (fun _ => rfl)]
    apply aligned
    intro r mem s
    simp only [Field,entry,Bool.and_eq_true,beq_iff_eq,Promises.Template.nested,scope]
    split <;> simp [dependency,compared r.2 s.2,Frame.same_iff]
termination_by sizeOf x
decreasing_by
  · simp_wf
    have h := Array.sizeOf_lt_of_mem (show v ∈ elems by simpa using ‹v ∈ elems.toList›)
    omega
  · apply Promises.field_size
    assumption

private theorem Rows.compose (a : Rows R xs ys) (b : Rows R ys zs)
    (step : ∀ x ∈ xs, ∀ y z, R x y → R y z → R x z) : Rows R xs zs := by
  induction a generalizing zs with
  | nil => cases b; exact .nil
  | cons r tail ih =>
    cases b with
    | cons s more =>
      exact .cons (step _ (by simp) _ _ r s) (ih more fun x m => step x (by simp [m]))

private theorem Rows.keys {R : α → α → Prop} (a : Rows R xs ys) (name : α → String)
    (key : ∀ x y, R x y → name x = name y) : xs.map name = ys.map name := by
  induction a with
  | nil => rfl
  | cons h tail ih => simp only [List.map_cons,key _ _ h,ih]

private theorem Rows.filter {R : α → α → Prop} (a : Rows R xs ys) (p : α → Bool)
    (match_ : ∀ x y, R x y → p x = p y) : Rows R (xs.filter p) (ys.filter p) := by
  induction a with
  | nil => exact .nil
  | @cons x y xs ys h tail ih =>
    simp only [List.filter_cons,match_ _ _ h]
    split
    · exact .cons h ih
    · exact ih

private theorem pass (name : α → String) (extra : String → Bool) (xs ys zs : List α)
    (sub : xs.map name ⊆ ys.map name) :
    prior name extra xs (prior name extra ys zs) = prior name extra xs zs := by
  unfold prior
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem]
  exact ⟨And.left,fun h => ⟨h,h.imp_right (fun m => sub m)⟩⟩

private theorem ordered (name : α → String) (extra : String → Bool)
    (a : Rows R xs (prior name extra xs ys)) (b : Rows R ys (prior name extra ys zs))
    (key : ∀ x y, R x y → name x = name y)
    (step : ∀ x ∈ xs, ∀ y z, R x y → R y z → R x z) : Rows R xs (prior name extra xs zs) := by
  have sub : xs.map name ⊆ ys.map name := by
    rw [a.keys name key]
    intro k m
    obtain ⟨x,hit,rfl⟩ := List.mem_map.mp m
    exact List.mem_map.mpr ⟨x,(List.mem_filter.mp hit).1,rfl⟩
  have filtered : Rows R (prior name extra xs ys) (prior name extra xs (prior name extra ys zs)) :=
    b.filter _ (fun x y h => by rw [key x y h])
  rw [pass name extra xs ys zs sub] at filtered
  exact a.compose filtered step

private theorem stable (name : α → String) (a : xs = prior name (fun _ => true) xs ys)
    (b : ys = prior name (fun _ => true) ys zs) : xs = prior name (fun _ => true) xs zs :=
  equalRows.mp (ordered name _ (equalRows.mpr a) (equalRows.mpr b)
    (fun _ _ h => congrArg name h) (fun _ _ _ _ h g => h.trans g))

theorem Saved.trans (a : Saved names x y) (b : Saved names y z) : Saved names x z := by
  unfold Saved at a
  split at a
  · cases z <;> simp [Saved] at b ⊢
    exact stable label a b
  · cases z <;> simp [Saved] at b ⊢
    exact stable Prod.fst a b
  · cases a; exact b

theorem Keeps.trans (a : Keeps x y) (b : Keeps y z) : Keeps x z := by
  unfold Keeps at a
  split at a
  · rename_i xs ys
    cases z <;> simp [Keeps,arrays] at b ⊢
    apply ((bound Keeps _ _).mp a).compose b
    exact fun v member _ _ h g => Keeps.trans h g
  · rename_i xs ys
    cases z <;> simp [Keeps,objects] at b ⊢
    apply ordered Prod.fst extensible ((bound Field _ _).mp a) b (fun _ _ h => h.1)
    intro r member s t left right
    unfold Field at *
    refine ⟨left.1.trans right.1,?_⟩
    rw [←left.1] at right
    by_cases ext : extensible r.1
    · simp only [ext,ite_true] at left right ⊢
      exact Saved.trans left.2 right.2
    · simp only [if_neg ext] at left right ⊢
      by_cases child : scope r.1 <;> simp [child] at left right ⊢
      · exact Keeps.trans left.2 right.2
      · exact left.2.trans right.2
  · cases a; exact b
termination_by sizeOf x
decreasing_by
  · have h := List.sizeOf_lt_of_mem member
    simp_all
    omega
  · have h := List.sizeOf_lt_of_mem member
    cases r
    simp_all
    omega

theorem Preserved.trans (a : Preserved x y) (b : Preserved y z) : Preserved x z := by
  unfold Preserved Agree at *
  rcases a with eq|h
  · rwa [eq]
  rcases b with eq|g
  · exact .inr (eq ▸ h)
  exact .inr (h.trans g)

end ViveProofs.Packages.Contracts.Template
