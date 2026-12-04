-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Fields
import Vive.Core.Result

namespace ViveProofs.Packages.Codec
open Lean

section
variable {α : Type} [FromJson α] [ToJson α]
variable {f : α → α}

def Reconstruct (f : α → α) := ∀ x, fromJson? (toJson x) = .ok (f x)

theorem Reconstruct.array (h : Reconstruct f) : Reconstruct (Array.map f) := by
  intro xs
  change (xs.map toJson).mapM fromJson? = .ok (xs.map f)
  have lists (ys : List α) : (ys.map toJson).mapM fromJson? = .ok (ys.map f) := by
    induction ys <;> simp_all [Reconstruct,bind,Except.bind,pure,Except.pure]
  rw [Array.mapM_eq_mapM_toList,Array.toList_map,lists,← Array.toList_map]
  rfl

theorem Reconstruct.list (h : Reconstruct f) : Reconstruct (List.map f) := by
  intro xs
  change (fromJson? (toJson xs.toArray)).map Array.toList = .ok (xs.map f)
  rw [h.array xs.toArray]
  simp [Except.map]

theorem Reconstruct.option [Payload α] (h : Reconstruct f) : Reconstruct (Option.map f) := by
  intro x
  cases x
  · rfl
  rename_i a
  have get (j : Json) (real_ : j ≠ .null) : fromJson? (α := Option α) j = (fromJson? j).map some := by
    cases j <;> first | contradiction | rfl
  change fromJson? (α := Option α) (toJson a) = _
  rw [get _ (Payload.present a),h a]; rfl
omit [FromJson α] in
theorem lookup_optional (x : Option α) (key name : String) :
    (Json.opt name x).reverse.lookup key = if key = name then x.map toJson else none := by
  by_cases h : key = name
  · subst name; cases x <;> simp [Json.opt]
  · have d : (key == name) = false := by simpa using h
    cases x <;> simp [Json.opt,List.lookup_cons,d,h]

omit [FromJson α] in
theorem optional_default (x : Option α) : (x.map toJson).getD .null = toJson x := by cases x <;> rfl

end

open Vive.Core
variable {α : Type} [FromJson α] {f : α → α}

def Fixed (f : α → α) := ∀ {j : Json} {x}, fromJson? j = .ok x → f x = x

private theorem list_fixed {js : List Json} {xs : List α} (p : Fixed f) (h : js.mapM fromJson? = .ok xs) : xs.map f = xs := by
  induction js generalizing xs with
  | nil => cases h; rfl
  | cons j js ih =>
    rw [List.mapM_cons] at h
    obtain ⟨a,read,next⟩ := Result.bind_ok h
    obtain ⟨as,rest,finish⟩ := Result.bind_ok next
    cases finish
    rw [List.map_cons,p read,ih rest]

theorem Fixed.array (p : Fixed f) : Fixed (Array.map f) := by
  intro j x h
  cases j <;> try contradiction
  rename_i ys
  have more : ys.mapM fromJson? = .ok x := h
  rw [Array.mapM_eq_mapM_toList] at more
  obtain ⟨xs,read,eq⟩ := Result.bind_ok more
  cases eq
  simp only [List.map_toArray,list_fixed p read]

theorem Fixed.list (p : Fixed f) : Fixed (List.map f) := by
  intro j x h
  change (fromJson? (α := Array α) j).map Array.toList = .ok x at h
  cases r : fromJson? (α := Array α) j <;> rw [r] at h
  · contradiction
  cases h
  rw [←Array.toList_map,p.array r]

theorem Fixed.option (p : Fixed f) : Fixed (Option.map f) := by
  intro j x h
  by_cases missing : j = .null
  · subst j; cases h; rfl
  have eq : fromJson? (α := Option α) j = (fromJson? (α := α) j).map some := by
    cases j <;> first | contradiction | rfl
  rw [eq] at h
  cases r : fromJson? (α := α) j <;> rw [r] at h
  · contradiction
  cases h
  exact congrArg some (p r)

theorem Fixed.field {err : String → String} (p : Fixed f) {j : Json} (h : (j.getObjValAs? _ key).mapError err = .ok x) : f x = x := by
  cases got : j.getObjValAs? α key <;> rw [got] at h
  · contradiction
  cases h
  exact p got

macro "unpack_read " h:ident : tactic =>
  `(tactic|
    ((conv at $h:ident => lhs; unpack_reader)
     repeat' obtain ⟨_, _, $h:ident⟩ := Result.bind_ok $h:ident
     cases $h:ident))

end ViveProofs.Packages.Codec
