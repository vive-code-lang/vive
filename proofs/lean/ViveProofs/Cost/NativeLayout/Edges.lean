-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.NativeLayout.Slots
import ViveProofs.Cost.Inline.Checked

/-! Every required C declaration precedes its user through a stored field, an array element, a referent or a vtable slot. Lexical interface slots reach only well-founded object declarations. -/
namespace ViveProofs.Cost.NativeLayout

open Vive.Core Vive.Core.Native

open Vive.Analysis.Postorder

inductive Link (rs : List Record) : Ty → Ty → Prop
  | array : Link rs (.array n t) t
  | arrayPrefix : Link rs (.arrayPrefix n t) (.array n t)
  | ref : Link rs (.ref t) t
  | field (row : rs.find? (·.name == n) = some r) (mem : f ∈ r.fieldsAt args) :
      Link rs (.named n args) f.ty
  | method (row : rs.find? (·.name == n) = some r) (mem : m ∈ r.vtable) (slot : v ∈ m.2)
      (layout : methodLayout? v = some u) : Link rs (.named n args) u

theorem actual (link : Edge (declarationDependencies p) t u) : Link p.records t u := by
  obtain ⟨xs,site,mem⟩ := link
  unfold declarationDependencies at site
  split at site
  · cases site; cases mem
  split at site
  · cases (Layout.child site).mp mem; exact .array
  · cases (Layout.child site).mp mem; exact .arrayPrefix
  · rcases (Layout.child site).mp mem with ⟨r,found,_,parts | slot⟩
    · obtain ⟨f,m,rfl⟩ := parts
      exact .field found m
    obtain ⟨_,m,_,h,layout⟩ := slot
    exact .method found m h layout
  · cases (Layout.child site).mp mem; exact .ref
  cases site; cases mem

theorem stored (r : rs.find? (·.name == n) = some decl) (f : item ∈ decl.fieldsAt args) :
    item.ty ∈ Inline.stored rs (.named n args) := by
  simp only [Inline.stored,findDecl?_eq,r]
  exact List.mem_map_of_mem f

def Ends (p : Checked) := Acc (fun child parent => Edge (declarationDependencies p) parent child)

theorem descend (valid : ∀x, Link p.records t x → Ends p x) : Ends p t := .intro _ fun x e=>valid x (actual e)

private theorem completed (ok : Object rs t) : ∃ o, ObjectShape.ofType rs t = .ok o := by
  unfold Object at ok
  cases read : ObjectShape.ofType rs t
  · rw [read] at ok;cases ok
  exact ⟨_,rfl⟩

private theorem array (h : Object rs (.array n t)) : Object rs t := by
  obtain ⟨o,read⟩ := completed h
  rw [ObjectShape.ofType] at read
  simp only [Ty.isScalar,Bool.false_eq_true,if_false,pure_bind] at read
  obtain ⟨_,child,_⟩ := Result.bind_ok read
  unfold Object; rw [child];rfl

private theorem reference (h : Object rs (.ref t)) : False := by
  obtain ⟨o,read⟩ := completed h
  simp [ObjectShape.ofType,Ty.isScalar,throw,throwThe,bind,Except.bind,pure,Except.pure] at read

private theorem fields (h : Object rs (.named n ts)) (find : rs.find? (·.name == n) = some r) :
    r.reprC ∧ ∀ f ∈ r.fieldsAt ts, Object rs f.ty := by
  obtain ⟨o,read⟩ := completed h
  rw [ObjectShape.ofType] at read
  simp only [Ty.isScalar,Bool.false_eq_true,if_false,pure_bind,find] at read
  split at read <;> try contradiction
  rename_i c
  have repr_ : r.reprC := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c).1).1
  obtain ⟨_,made,_⟩ := Result.bind_ok read
  refine ⟨repr_,fun f m=>?_⟩
  obtain ⟨_,_,ok⟩ := Result.mapM_keeps made m
  unfold Object;rw [ok];rfl

/-- The type of a checked C object can only contain arrays and
    public C products. In lexical programs these contain no methods. -/
theorem object {p : Checked} (input : Separate p.records) (t : Ty) (layout : Inline.Sized p.records t)
    (h : Object p.records t) : Ends p t := by
  induction layout with
  | intro t _ ih =>
    apply descend
    intro x link
    cases link with
    | array => exact ih _ List.mem_cons_self (array h)
    | arrayPrefix =>
      obtain ⟨_,read⟩ := completed h
      simp [ObjectShape.ofType,Ty.isScalar,throw,throwThe,bind,Except.bind,pure,Except.pure] at read
    | ref => exact (reference h).elim
    | field row mem => exact ih _ (stored row mem) ((fields h row).2 _ mem)
    | method row mem _ _ =>
      rw [input _ (List.mem_of_find?_eq_some row) (fields h row).1] at mem
      cases mem

theorem OwnerShape.ends (shape : OwnerShape p.records t) : Ends p t := by
  induction shape with
  | leaf ok => apply descend; intro x link; cases link <;> contradiction
  | array _ ih => apply descend; intro x link; cases link; exact ih
  | record row plain _ ih =>
    apply descend
    intro x link
    cases link with
    | field found mem =>
      cases Option.some.inj (row.symm.trans found)
      exact ih _ (List.mem_map_of_mem mem)
    | method found mem _ _ =>
      cases Option.some.inj (row.symm.trans found)
      rw [plain] at mem
      cases mem

theorem boundary (input : Separate p.records) (layouts : Inline.Layouts p.records) (kind : Boundary p.records t mode) :
    Ends p t := by
  rcases kind with (⟨e,store⟩|⟨_,e,store⟩)|(byte|rfl)|table|⟨e,how,owner⟩|o
  · -- The store descriptor has no inline resident.
    rcases store with rfl | rfl <;> apply descend <;> intro _ link <;> cases link
  · rcases store with rfl | rfl <;> apply descend <;> intro _ ref <;> cases ref
    all_goals apply descend; intro _ link; cases link
  · unfold Ty.isByteView at byte
    split at byte <;> try contradiction
    all_goals apply descend; intro _ link; cases link
  · apply descend; intro _ link; cases link
  · refine .intro _ fun _ link => ?_
    obtain ⟨xs,site,mem⟩ := link
    change Foreign.sharedInterface p.findRecord? t = true at table
    simp only [declarationDependencies,table,↓reduceIte] at site
    cases site; cases mem
  · rcases how with ⟨_,rfl⟩ | rfl
    · apply descend; intro _ link; cases link
      exact owner.ends
    · exact owner.ends
  unfold referent at o
  split at o
  · apply descend
    intro x link
    cases link
    exact object input _ (layouts _) o
  · apply descend;intro _ link;cases link
  · apply descend;intro _ link;cases link
  exact object input _ (layouts _) o

theorem accessible (input : Separate p.records) (layouts : Inline.Layouts p.records) (checked_ : Interfaces p.records) (t : Ty) :
    Ends p t := by
  have ready := layouts t
  induction ready with
  | intro t _ ih =>
    apply descend
    intro x link
    cases link with
    | array | ref => exact ih _ List.mem_cons_self
    | arrayPrefix =>
      apply descend
      intro _ link
      cases link
      exact ih _ List.mem_cons_self
    | field row mem => exact ih _ (stored row mem)
    | method row m slot layout =>
      have selected {v : Ty × MethodMode} (h : methodLayout? v = some x) : v.1 = x := by
        unfold methodLayout? Foreign.transferStore? at h
        repeat' first | exact Option.some.inj h | contradiction | split at h
      cases selected layout
      exact boundary input layouts (checked_ _ (List.mem_of_find?_eq_some row) _ m _ slot)

end ViveProofs.Cost.NativeLayout
