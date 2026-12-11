-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Data.Assignment
import ViveProofs.CoreSyntax.StorageOp.Data.Lookup
import ViveProofs.CoreSyntax.StorageOp.Data.Loop
import ViveProofs.CoreSyntax.StorageOp.Guards
import Vive.Core.Check.Resolve.Data

/-! Array transfers use the declared length and a repeated
    element type. Product transfers use the visible record's
    fields after substitution, in declaration order. -/
namespace ViveProofs.CoreSyntax.StorageOp.Data
open Vive.Core
open Vive.Identifier (distinct_iff)
open Check (OperandScope fieldsFor resolveProduct)
open Header (bind_iff)

inductive Schema (rs : List Record) (origin : LayoutSite) : Ty → List Ty → Prop
  | array : Schema rs origin (.array n t) (List.replicate n t)
  | record (hit : First rs Record.name name r) (access : Open (r.layoutAuthority origin) r) (plain : r.cases = []) :
      Schema rs origin (.named name args) ((r.fieldsAt args).map Field.ty)

def Product (rs : List Record) (s : OperandScope) (i : Nat) (ws : List String) (ids : List Nat) :=
  ∃ ts, Schema rs s.decl.layoutSite (s.slot i).ty ts ∧ Assignment s ts ws ids ∧ (i::ids).Nodup

theorem fields_iff : fieldsFor p s i ws = .ok ids ↔ Product p.records s i ws ids := by
  unfold fieldsFor
  constructor
  · intro h
    dsimp only at h
    split at h
    · rename_i n t ty
      simp only [pure_bind,refused_bind,require,beq_iff_eq] at h
      obtain ⟨cnt,more⟩ := h
      obtain ⟨_,read,more⟩ := bind_iff.mp more
      obtain ⟨_,distinct,eq⟩ := bind_iff.mp more
      cases eq
      exact ⟨_,ty.symm ▸ .array,(Assignment.uniform n s).mp ⟨cnt,read⟩,distinct_iff.mp distinct⟩
    · simp only [pure_bind] at h
      split at h <;> try contradiction
      rename_i name args ty
      obtain ⟨r,found,more⟩ := bind_iff.mp h
      simp only [pure_bind,refused_bind,forbid,require,open_iff,List.isEmpty_iff,beq_iff_eq] at more
      obtain ⟨_,allowed,plain,cnt,more⟩ := more
      obtain ⟨_,read,more⟩ := bind_iff.mp more
      obtain ⟨_,distinct,more⟩ := bind_iff.mp more
      obtain ⟨check,rfl⟩ := (check_iff ..).mp more
      refine ⟨(r.fieldsAt args).map Field.ty,?_,?_,distinct_iff.mp distinct⟩
      · rw [ty]; exact .record (lookup.mp found) allowed plain
      exact (Assignment.separate _ s).mp ⟨by simpa [Record.fieldsAt] using cnt,read,check⟩
  · rintro ⟨ts,schema,assigned,distinct⟩
    generalize eq : (s.slot i).ty = ty at schema
    dsimp only
    rw [eq]
    cases schema with
    | @array n t =>
      obtain ⟨cnt,read⟩ := (Assignment.uniform n s).mpr assigned
      simp [cnt,read,(distinct_iff (u := ())).mpr distinct,bind,Except.bind,pure,Except.pure]
    | @record name r args hit allowed plain =>
      obtain ⟨cnt,read,check⟩ := (Assignment.separate _ s).mpr assigned
      simp only [Record.fieldsAt,List.length_map] at cnt
      dsimp only
      simp only [pure_bind]
      refine bind_iff.mpr ⟨r,lookup.mpr hit,?_⟩
      simp only [pure_bind,refused_bind,forbid,require,open_iff,List.isEmpty_iff,beq_iff_eq]
      refine ⟨Bool.eq_false_iff.mp allowed.1,allowed,plain,cnt,?_⟩
      exact bind_iff.mpr ⟨ids,read,bind_iff.mpr ⟨(),distinct_iff.mpr distinct,(check_iff ..).mpr ⟨check,rfl⟩⟩⟩

def Transfer (rs : List Record) (s : OperandScope) (unpack : Bool) (base : String) (fields : List String) (op : Op) :=
  ∃ i ids, SystemOp.Place s base i ∧ Product rs s i fields ids ∧ (if unpack then Op.unpack i ids else Op.pack i ids) = op

theorem product_iff : resolveProduct p s mode base fields = .ok op ↔ Transfer p.records s mode base fields op := by
  simp only [resolveProduct,Transfer,SystemOp.Place,bind_iff,fields_iff,pure,Except.pure,Except.ok.injEq,exists_and_left]

end ViveProofs.CoreSyntax.StorageOp.Data
