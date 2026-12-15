-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.KeyRequests.Layouts
import Vive.Core.Typing.Substitution
import Vive.Core.Requirements.Permissions
import Vive.Core.Check.Signatures

/-! A formed concrete key with its validated source permission justifies every worker derived from it, including borrowed wrappers and projected fields. -/
namespace ViveProofs.Cost.KeyRequests

open Vive.Core KeyLower KeyLower.Requests Result

open Typing (Duty Formed Representation Nominal)
open Requirements (Valid)

def Uses (kind : Keys.Kind) (d : Duty) := d = .key ∨ (d = .order ∧ kind = .compareRef)

def Permitted (rs : List Record) (k : Key) :=
  Representation rs [] k.2 ∧ ∃ d, Uses k.1 d ∧ Valid rs d k.2

private theorem value (type : Representation rs [] ty) (kind : d = Duty.key ∨ d = .order) (permit : Valid rs d ty) :
    Concrete rs ty := by
  obtain ⟨xs,read,_⟩ := permit.children
  cases ty
  case word => exact .inl .word
  case octet => exact .inl .octet
  case integer => exact .inl .integer
  case owner => exact .inl .owner
  case named n ts =>
    obtain ⟨r,h,_,_⟩ := type.nominal
    rw [findDecl?_eq] at h
    exact .inr ⟨_,_,_,rfl,h⟩
  case var n =>
    cases type.variable
  all_goals rcases kind with rfl|rfl <;> cases read

theorem Permitted.concrete (p : Permitted rs k) : Concrete rs k.2 :=
  let ⟨t,_,d,ok⟩ := p
  value t (d.imp_right And.left) ok

private theorem uses (r : Uses k d) (hit : k.borrowed? t = some b) : Uses b d := by
  rcases r with rfl|⟨_,rfl⟩
  · exact .inl rfl
  simp [Keys.Kind.borrowed?] at hit

private theorem projected {r : Record} (chosen : Uses k d) (row : findDecl? rs Record.name n = some r)
    (read : d.children rs (.named n ts) = some xs) (m : f ∈ fields k r ts) : f.ty ∈ xs := by
  change (findDecl? rs Record.name n >>= _) = some xs at read
  rw [row] at read
  rcases chosen with rfl|⟨rfl,rfl⟩
  all_goals
    cases projection : r.hasOrderProjection <;> simp [projection,guard,failure] at read
  all_goals
    -- A successful projection has already passed its record guards.
    repeat'
      rw [Option.bind_eq_some] at read
      obtain ⟨_,_,read⟩ := read
    rw [←Option.some.inj read]
    first | exact List.mem_map_of_mem (contained m) | exact List.mem_map_of_mem (show f ∈ r.orderFieldsAt ts from m)

def Typed (rs : List Record) := ∀ r ∈ rs, Nominal rs r

theorem Permitted.child (rs_ : Typed rs) (h : Permitted rs k) (rule : Recipe rs k children) (m : x ∈ children) :
    Permitted rs x := by
  obtain ⟨type,d,kind,permit⟩ := h
  cases rule with
  | borrowed b =>
    rw [List.mem_singleton.mp m]
    exact ⟨type,d,uses kind b,permit⟩
  | fold =>
    rw [List.mem_singleton.mp m]
    rcases kind with yes|⟨_,invalid⟩
    · exact ⟨type,d,.inl yes,permit⟩
    cases invalid
  | scalar _ _ => cases m
  | record _ row =>
    obtain ⟨f,in_,rfl⟩ := List.mem_map.mp m
    obtain ⟨r,hit,len,ts⟩ := type.nominal
    rw [findDecl?_eq,row] at hit
    cases Option.some.inj hit
    have ok := rs_ _ (List.mem_of_find?_eq_some row)
    have field := ok.field len ts (List.mem_map_of_mem (contained in_))
    obtain ⟨children,check_,present⟩ := permit.children
    exact ⟨field,d,kind,present _ (projected kind (by rwa [findDecl?_eq]) check_ in_)⟩

theorem required (rs_ : Typed rs) (ok : ∀ k, first k → Permitted rs k) (use_ : Required rs first k) : Permitted rs k := by
  induction use_ with
  | direct d => exact ok _ d
  | child _ r m ih => exact ih.child rs_ r m

theorem granted (ok : check raw = .ok p) (read : ∀ e ∈ all.flatMap (events p), e.isOk)
    (primary : ∀ k, Direct p all k → Permitted p.records k) : ∃ out, requests p all = .ok out :=
  (checked_iff ok).mpr ⟨read,fun _ m=>(required (check_nominal_types ok) primary m).concrete⟩

end ViveProofs.Cost.KeyRequests
