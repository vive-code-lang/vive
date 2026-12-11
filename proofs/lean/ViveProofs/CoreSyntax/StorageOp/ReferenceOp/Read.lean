-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.ReferenceOp.Place

/-! A read selects either a storage measure or a declared
    place. These cases are disjoint, including a nominal
    product with a field named len or capacity. -/
namespace ViveProofs.CoreSyntax.StorageOp.ReferenceOp
open Vive.Core
open Check (OperandScope resolveReferenceOp storageMeasure?)
open Header (bind_iff)
open SystemOp (typed_iff)

theorem apart (q : Query s dst i ks op) (v : Copy rs s dst i ks op') : False := by
  obtain ⟨_,_,rfl,measure,_⟩ := q
  obtain ⟨_,_,route,_⟩ := v
  exact measure.apart route

private theorem copy_iff (rs : List Record) (s : OperandScope) (dst : String) (i : Nat) (keys : List String) :
    (do
      let (path,t) ← FieldProjection.resolve rs s.decl.layoutSite (s.slot i).ty keys
      Requirements.Property.duplicate.check rs t
      return Op.readPlace (← s.typed dst t) i t path) = .ok op ↔ Copy rs s dst i keys op := by
  simp only [Copy,Args.one,bind_iff,typed_iff,pure,Except.pure,Except.ok.injEq,Prod.exists,
    Fields.route_iff,exists_and_right,requires_iff]

private theorem noTag (route : Fields.Route rs origin ty ["tag"] path leaf) :
    ty.tagAccess? (findDecl? rs Record.name) origin.file = none := by
  have same : (Vive.Compiler.Correspondence.Framed.FieldLoan.owner ty).2 = ty.referent := by cases ty <;> rfl
  obtain ⟨_,fields⟩ := route
  rw [same] at fields
  generalize path.fieldsRev.reverse = indices at fields
  cases fields with
  | field member _ =>
    obtain ⟨n,args,r,_,name_,found,plain,_⟩ := member
    have empty : r.cases = [] := by simpa using plain
    simp [Ty.tagAccess?,name_,found,empty,guard]

private theorem viewStride_iff : Check.viewStride? rs ty = some (.ok size) ↔ ViewStride rs ty size := by
  cases ty <;> simp [Check.viewStride?,ViewStride,ObjectShape.layoutOf,eq_comm]
  rename_i w elem
  cases ObjectShape.ofType rs elem <;> simp [Except.map]

private theorem noStride (route : Fields.Route rs origin ty ["stride"] path leaf) :
    Check.viewStride? rs ty = none := by
  cases ty <;> try rfl
  all_goals cases Fields.route_iff.mpr route

private theorem choose (s : OperandScope) (i : Nat) (dst : String) (ks : List String) (next : Result Op)
    (done : next = .ok op ↔ Copy rs s dst i ks op) :
    (do
      if let [k] := ks then
        if let some use := storageMeasure? (s.slot i).ty k then return use.op (← s.typed dst .word) i
        if k == "tag" then
          if let some b := (s.slot i).ty.tagAccess? (findDecl? rs Record.name) s.decl.origin then
            return .scalar (← s.typed dst .word) (.tag i b)
        if k == "stride" then
          if let some stride := Check.viewStride? rs (s.slot i).ty then
            let size ← stride
            unless size < UInt64.size do throw "view stride exceeds a word"
            return .set (← s.typed dst .word) (.lit size.toUInt64)
      next) = .ok op ↔ Query s dst i ks op ∨ Stride rs s dst i ks op ∨ Discriminant rs s dst i ks op ∨ Copy rs s dst i ks op := by
  simp only [Discriminant]
  rcases ks with _ | ⟨k, _ | ⟨_,_⟩⟩
  · simp [Query,Stride,done]
  · cases found : storageMeasure? (s.slot i).ty k with
    | none =>
      by_cases tag : k = "tag"
      · subst k
        cases picked : (s.slot i).ty.tagAccess? (findDecl? rs Record.name) s.decl.origin with
        | none => simp [Query,←measure_iff,found,picked,Stride,done]
        | some b =>
          have no : ¬ Copy rs s dst i ["tag"] op := by
            rintro ⟨_,_,route,_⟩
            have impossible := noTag route
            simp only [Proc.layoutSite] at impossible
            rw [impossible] at picked
            cases picked
          simp [Query,←measure_iff,found,Stride,picked,no,bind_iff,typed_iff,Args.one,pure,Except.pure]
      simp only [beq_eq_false_iff_ne.mpr tag, Bool.false_eq_true, if_false, List.cons.injEq,tag,
         false_and, false_or]
      by_cases named : k = "stride"
      · subst k
        simp only [found,beq_self_eq_true,if_true]
        cases selected : Check.viewStride? rs (s.slot i).ty with
        | none => simp [Query,←measure_iff,found,Stride,←viewStride_iff,selected,done]
        | some stride =>
          have no : ¬ Copy rs s dst i ["stride"] op := by
            rintro ⟨_,_,route,_⟩
            rw [noStride route] at selected
            cases selected
          cases stride with
          | error _ => simp [Query,←measure_iff,found,Stride,←viewStride_iff,selected,no,bind,Except.bind,pure,Except.pure]
          | ok size =>
            by_cases fits : size < UInt64.size <;>
              simp [Query,←measure_iff,found,Stride,←viewStride_iff,selected,no,fits,bind_iff,typed_iff,
                Args.one,pure,Except.pure,throw,throwThe]
      · simp [Query,←measure_iff,found,Stride,done,named]
    | some f =>
      have no : ¬ Copy rs s dst i [k] op := by
        rintro ⟨_,_,r,_⟩; exact (measured found).apart r
      have other : k ≠ "stride" := by rintro rfl; simp [storageMeasure?] at found
      have key : k ≠ "tag" := by rintro rfl; simp [storageMeasure?] at found
      simp [Query,Stride,other,key,←measure_iff,found,no,bind_iff,typed_iff,Args.one,pure,Except.pure]
  · simp [Query,Stride,done]

theorem read_iff : resolveReferenceOp p s ("read.place"::dst::src::keys) = .ok op ↔
    Read p.records s dst src keys op := by
  let fields := (s.projection src keys).2
  constructor
  · intro ok
    obtain ⟨i,name,rest⟩ := bind_iff.mp ok
    exact ⟨i,name,(choose s i dst fields _ (copy_iff p.records s dst i fields)).mp rest⟩
  · rintro ⟨i,name,read⟩
    exact bind_iff.mpr ⟨i,name,(choose s i dst fields _ (copy_iff p.records s dst i fields)).mpr read⟩

end ViveProofs.CoreSyntax.StorageOp.ReferenceOp
