-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.ReferenceOp.Place

/-! A read selects either a storage measure or a declared
    place. These cases are disjoint, including a nominal
    product with a field named len or capacity. -/
namespace ViveProofs.CoreSyntax.StorageOp.ReferenceOp
open Vive.Core
open Check (OperandScope resolveOrdinaryOp storageProperty)
open Header (bind_iff)
open SystemOp (typed_iff)

theorem apart (q : Query s dst i ks op) (v : Copy rs s dst i ks op') : False := by
  obtain ⟨_,_,rfl,measure,_⟩ := q
  obtain ⟨_,_,route,_⟩ := v
  exact measure.apart route

private theorem copy_iff (rs : List Record) (s : OperandScope) (dst : String) (i : Nat) (keys : List String) :
    (do
      let (path,t) ← FieldProjection.resolve rs s.decl.origin (s.slot i).ty keys
      Requirements.Property.duplicate.check rs t
      return Op.readPlace (← s.typed dst t) i t path) = .ok op ↔ Copy rs s dst i keys op := by
  simp only [Copy,Args.one,bind_iff,typed_iff,pure,Except.pure,Except.ok.injEq,Prod.exists,
    Fields.route_iff,exists_and_right,requires_iff]

private theorem choose (s : OperandScope) (i : Nat) (dst : String) (ks : List String) (next : Result Op)
    (done : next = .ok op ↔ Copy rs s dst i ks op) :
    (do
      if let [k] := ks then
        if let some use := storageProperty (s.slot i).ty k then return use (← s.typed dst .word) i
      next) = .ok op ↔ Query s dst i ks op ∨ Copy rs s dst i ks op := by
  rcases ks with _ | ⟨k, _ | ⟨_,_⟩⟩
  · simp [Query,done]
  · cases found : storageProperty (s.slot i).ty k with
    | none => simp [Query,←measure_iff,found,done]
    | some f =>
      have no : ¬ Copy rs s dst i [k] op := by
        rintro ⟨_,_,r,_⟩; exact (measure_iff.mp found).apart r
      simp [Query,←measure_iff,found,no,bind_iff,typed_iff,Args.one,pure,Except.pure]
  · simp [Query,done]

theorem read_iff : resolveOrdinaryOp p s ("read.place"::dst::src::keys) = .ok op ↔
    Read p.records s dst src keys op := by
  constructor
  · intro ok
    obtain ⟨i,name,rest⟩ := bind_iff.mp ok
    exact ⟨i,name,(choose s i dst keys _ (copy_iff p.records s dst i keys)).mp rest⟩
  · rintro ⟨i,name,read⟩
    exact bind_iff.mpr ⟨i,name,(choose s i dst keys _ (copy_iff p.records s dst i keys)).mpr read⟩

end ViveProofs.CoreSyntax.StorageOp.ReferenceOp
