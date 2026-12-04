-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Effects.Identity

/-! A permit path begins at an incoming slot. At each step the
    referent selects a nominal declaration, whose instantiated
    fields determine the position and type of the projection. -/
namespace ViveProofs.CoreSyntax.Policy
open Vive.Core (Slot Ty Record Field)
open Vive.Core.Effects (Permit)

abbrev Bound := String × Nat × List Nat

def Nominal (rs : List Record) (n : String) (r : Record) :=
  r.name = n ∧ ∃ xs ys, rs = xs ++ r :: ys ∧ ∀ x ∈ xs, x.name ≠ n

theorem nominal_iff : rs.find? (fun r : Record => r.name == name) = some t ↔ Nominal rs name t := by
  simp [Nominal,List.find?_eq_some_iff_append]

def FieldAt (fields : List Field) (key : String) (i : Nat) (ty : Ty) :=
  ∃ h : i < fields.length, fields[i].name = key ∧ fields[i].ty = ty ∧ ∀ j (lt : j < i), fields[j].name ≠ key

theorem field_iff {fs : List Field} {i : Nat} :
    (fs.findIdx? (·.name == key) = some i ∧ fs[i]!.ty = ty) ↔ FieldAt fs key i ty := by
  simp only [List.findIdx?_eq_some_iff_getElem,beq_iff_eq]
  constructor
  · rintro ⟨⟨h,n,e⟩,t⟩
    exact ⟨h,n,by simpa [h] using t,e⟩
  · rintro ⟨h,n,t,e⟩
    exact ⟨⟨h,n,e⟩,by simpa [h] using t⟩

def Projection (rs : List Record) (source : Ty) (key : String) (i : Nat) (result : Ty) :=
  ∃ n params r, source.referent = .named n params ∧ Nominal rs n r ∧ FieldAt (r.fieldsAt params) key i result

theorem Projection.unique (one : Projection rs source key i a) (two : Projection rs source key j b) : i = j ∧ a = b := by
  obtain ⟨n,ts,r,v,s,p⟩ := one
  obtain ⟨m,us,q,w,t,h⟩ := two
  obtain ⟨rfl,rfl⟩ := Ty.named.inj (v.symm.trans w)
  cases Option.some.inj ((nominal_iff.mpr s).symm.trans (nominal_iff.mpr t))
  obtain ⟨i',a'⟩ := field_iff.mpr p
  obtain ⟨j',b'⟩ := field_iff.mpr h
  cases Option.some.inj (i'.symm.trans j')
  exact ⟨rfl,a'.symm.trans b'⟩

inductive Path (rs : List Record) : Ty → List String → List Nat → Ty → Prop where
  | root : Path rs source [] [] source
  | field (pick : Projection rs source k i t) (tail : Path rs t ks is_ final_) :
      Path rs source (k::ks) (i::is_) final_

theorem Path.length (p : Path rs source keys path t) : keys.length = path.length := by
  induction p <;> simp [*]

theorem Path.unique (x : Path rs ty keys xs a) (y : Path rs ty keys ys b) : xs = ys ∧ a = b := by
  induction x generalizing ys b with
  | root => cases y; exact ⟨rfl,rfl⟩
  | field p _ ih =>
    cases y with
    | field q next =>
      obtain ⟨rfl,rfl⟩ := p.unique q
      obtain ⟨rfl,rfl⟩ := ih next
      exact ⟨rfl,rfl⟩

theorem Path.append (a : Path rs s ks pre t) (b : Path rs t ns post v) :
    Path rs s (ks ++ ns) (pre ++ post) v := by
  induction a with
  | root => exact b
  | field h _ ih => exact .field h (ih b)

def Routed (rs : List Record) (ty : Ty) (permit : Permit) (b : Bound) :=
  ∃ path terminal, Path rs ty permit.fields path terminal ∧ b = (permit.effect,permit.slot,path)

def Resolved (rs : List Record) (args : List Slot) (permit : Permit) (b : Bound) :=
  ∃ slot, args[permit.slot]? = some slot ∧ slot.live = true ∧ Routed rs slot.ty permit b

theorem Resolved.signature (h : Resolved rs args permit b) :
    b.1 = permit.effect ∧ b.2.1 = permit.slot ∧ permit.slot < args.length ∧ b.2.2.length = permit.fields.length := by
  obtain ⟨slot,m,_,path,t,route,rfl⟩ := h
  exact ⟨rfl,rfl,(List.getElem?_eq_some_iff.mp m).1,route.length.symm⟩

end ViveProofs.CoreSyntax.Policy
