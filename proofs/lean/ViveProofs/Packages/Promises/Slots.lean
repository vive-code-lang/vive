-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Promises.Profile

/-! Exact parent lists and alternatives of a slot are part of its
    public contract, including the order of two product roles. -/
namespace ViveProofs.Packages.Contracts.Frame
open Lean Vive.Core Vive.Compiler.Package

variable {s t : Slot} {x y : LoanOrigin String}

theorem same_origin (tag : relation x = relation y) (eq : x.roots = y.roots) : x = y := by
  cases x <;> cases y <;> simp_all [relation,LoanOrigin.roots]

theorem valid_slot (s : Slot) : Wire.Object.Valid (Promises.slot s) := by rw [slot]; apply Wire.Object.valid

theorem published : (Promises.slot s).getObjVal? k = .ok v ↔ (k,v) ∈ slotRows s := by
  rw [slot,Wire.Object.field (slot_distinct _)]

theorem parents (o : LoanOrigin String) : (Promises.slot s).getObjVal? (relation o) = .ok v ↔
    ∃ p, s.origins = some p ∧ relation p = relation o ∧ toJson p.roots = v := by
  have distinct : relation o ≠ "name" ∧ relation o ≠ "type" ∧ relation o ≠ "brand" := by cases o <;> simp [relation]
  rw [published]
  simp [slotRows,slotBase,origins,distinct.1,distinct.2.1,distinct.2.2,Ne.symm distinct.2.2]

theorem carried_origins (eq : Agree (Promises.slot s) (Promises.slot t)) (x : LoanOrigin String)
    (present : s.origins = some x) : t.origins = some x := by
  obtain ⟨_,found,same⟩ := eq.lookup (valid_slot s) (valid_slot t) ((parents x).mpr ⟨x,present,rfl,rfl⟩)
  obtain ⟨p,get,kind,rfl⟩ := (parents x).mp found
  rw [same_origin kind (ordered same.symm)] at get
  exact get

theorem kept_origins (eq : Agree (Promises.slot s) (Promises.slot t)) : s.origins = t.origins := by
  apply Option.ext
  intro x
  exact ⟨carried_origins eq x,carried_origins eq.symm x⟩

def atKey (j : Json) (name : String) := (j.getObjVal? name).toOption.map read

theorem same_key (eq : Agree a b) (l : Wire.Object.Valid a) (r : Wire.Object.Valid b) (key : String) :
    atKey a key = atKey b key := by
  unfold atKey
  cases e : a.getObjVal? key with
  | ok v =>
    obtain ⟨val,h,same⟩ := eq.lookup l r e
    rw [h]; exact congrArg some same
  | error err =>
    cases h : b.getObjVal? key with
    | error _ => rfl
    | ok v =>
      obtain ⟨_,found,_⟩ := eq.symm.lookup r l h
      rw [e] at found; contradiction

theorem brand (s : Slot) : atKey (Promises.slot s) "brand" = s.brand.map (read ∘ toJson) := by
  have offer (v) : (Promises.slot s).getObjVal? "brand" = .ok v ↔ ∃ f, s.brand = some f ∧ toJson f = v := by
    have neq (o : LoanOrigin String) : relation o ≠ "brand" := by cases o <;> simp [relation]
    simp [published,slotRows,slotBase,origins,neq]
  unfold atKey
  cases b : s.brand with
  | none =>
    cases h : (Promises.slot s).getObjVal? "brand" with
    | error _ => rfl
    | ok v => obtain ⟨_,found,_⟩ := (offer _).mp h; rw [b] at found; contradiction
  | some x => rw [(offer _).mpr ⟨x,b,rfl⟩]; rfl

def components (a : IR.FieldIdentity) : Wire.Object.Fields :=
  [("frame",toJson a.frame),("index",toJson a.index),("owner",toJson a.owner)]

theorem field_identity {a b : IR.FieldIdentity} (eq : Agree (toJson a) (toJson b)) : a = b := by
  change Agree (Json.mkObj (components a)) (Json.mkObj (components b)) at eq
  have get (k v w) (l : (k,v) ∈ components a) (r : (k,w) ∈ components b) : Agree v w :=
    eq.field (name := k) (Wire.Object.valid _) (Wire.Object.valid _)
      ((Wire.Object.field (by simp [components])).mpr l) ((Wire.Object.field (by simp [components])).mpr r)
  have f := get "frame" (toJson a.frame) (toJson b.frame) (by simp [components]) (by simp [components])
  have i := get "index" (toJson a.index) (toJson b.index) (by simp [components]) (by simp [components])
  have o := get "owner" (toJson a.owner) (toJson b.owner) (by simp [components]) (by simp [components])
  simp only [Agree,text,Value.text.injEq] at f o
  change read (.num ⟨a.index,0⟩) = read (.num ⟨b.index,0⟩) at i
  rw [read,read] at i
  have eqi : a.index = b.index := Int.ofNat.inj (congrArg JsonNumber.mantissa (Value.number.inj i))
  cases a; cases b; simp_all

theorem kept_brand (eq : Agree (Promises.slot s) (Promises.slot t)) : s.brand = t.brand := by
  have same := same_key eq (valid_slot s) (valid_slot t) "brand"
  rw [brand,brand] at same
  cases a : s.brand <;> cases b : t.brand <;> simp [a,b] at same ⊢
  exact field_identity same

structure Signature where
  name : String
  ty : Value
  brand : Option IR.FieldIdentity
  origins : Option (LoanOrigin String)

def visible (s : Slot) : Signature := ⟨s.name,read (toJson s.ty),s.brand,s.origins⟩

theorem signature (eq : Agree (Promises.slot s) (Promises.slot t)) : visible s = visible t := by
  have same (k v w) (left : (k,v) ∈ slotBase s) (right : (k,w) ∈ slotBase t) : Agree v w :=
    eq.field (name := k) (valid_slot s) (valid_slot t)
      (published.mpr (by simp [slotRows,left])) (published.mpr (by simp [slotRows,right]))
  have name := same "name" (toJson s.name) (toJson t.name) (by simp [slotBase]) (by simp [slotBase])
  have ty := same "type" (toJson s.ty) (toJson t.ty) (by simp [slotBase]) (by simp [slotBase])
  simp only [Agree,text,Value.text.injEq] at name
  simp only [visible,name,show read (toJson s.ty) = read (toJson t.ty) from ty,kept_brand eq,kept_origins eq]

private theorem positions (xs ys : List Slot) (same : xs.map (read ∘ Promises.slot) = ys.map (read ∘ Promises.slot)) :
    xs.map visible = ys.map visible := by
  induction xs generalizing ys with
  | nil => simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      have parts := List.cons.inj same
      rw [List.map_cons,List.map_cons,signature parts.1,ih _ parts.2]

theorem Exits.positions (h : Exits d e) : d.args.map visible = e.args.map visible :=
  Frame.positions _ _ (by simpa only [Frame.slots,List.map_map] using h.slots)

theorem update {x y : Option Json} (h : Replaces m x n y) :
    Exits (clientSignature m.signature) (clientSignature n.signature) :=
  exits h.frame.symm

end ViveProofs.Packages.Contracts.Frame
