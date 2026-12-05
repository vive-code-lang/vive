-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.NativeLayout.Profile

/-! An object descriptor already admitted by a publisher has exactly
    the same C representation in a larger, compatible catalog. -/
namespace ViveProofs.Cost.NativeLayout
open Vive.Core

private theorem copied {f g : α → Result β} {xs : List α} (run : xs.mapM f = .ok ys)
    (extends_ : ∀ x ∈ xs, ∀ y, f x = .ok y → g x = .ok y) : xs.mapM g = .ok ys := by
  induction xs generalizing ys with
  | nil => exact run
  | cons x xs ih =>
    rw [List.mapM_cons] at run ⊢
    obtain ⟨_,head,run⟩ := Result.bind_ok run
    obtain ⟨_,rest,run⟩ := Result.bind_ok run
    rw [extends_ _ (.head _) _ head,ih rest (List.forall_mem_cons.mp extends_).2]
    exact run

theorem object_in (embed : Inline.Embeds rs target) (layout : Inline.Sized rs t)
    (valid : ObjectShape.ofType rs t = .ok shape) : ObjectShape.ofType target t = .ok shape := by
  induction layout generalizing shape with
  | intro t _ ih =>
    rw [ObjectShape.ofType.eq_def] at valid ⊢
    by_cases scalar : t.isScalar
    · rw [if_pos scalar] at valid ⊢
      exact valid
    simp only [if_neg scalar,pure_bind] at valid ⊢
    cases t with
    | array n elem =>
      obtain ⟨_,read,run⟩ := Result.bind_ok valid
      dsimp only
      rw [ih elem (.head _) read]
      exact run
    | named name args =>
      cases found : rs.find? (·.name == name) with
      | none => simp [found] at valid
      | some r =>
        have read : findDecl? rs Record.name name = some r := by rwa [findDecl?_eq]
        obtain ⟨member,label⟩ := findDecl?_member read
        obtain ⟨dst,present,same⟩ := embed _ member
        rw [findDecl?_eq,label] at present
        simp only [found,present,←same.product,←same.alignment] at valid ⊢
        by_cases product_ : r.isCProduct <;> simp only [product_,Bool.false_eq_true,↓reduceIte,pure_bind] at valid ⊢
        · obtain ⟨fs,frozen,run⟩ := Result.bind_ok valid
          have use_ : (r.fieldsAt args).mapM (fun f => ObjectShape.ofType target f.ty) = .ok fs := by
            apply copied frozen
            intro f mem field ok
            exact ih f.ty (by simp only [Inline.stored,read]; exact List.mem_map_of_mem mem) ok
          rw [Inline.scan_types,←same.at_types,←Inline.scan_types,use_]
          exact run
        · contradiction
    | _ => exact valid

private theorem interface_in (embed : Inline.Embeds rs target)
    (has : Foreign.isInterface rs t) : Foreign.isInterface target t := by
  cases t <;> try contradiction
  rename_i name args
  unfold Foreign.isInterface at *
  cases found : rs.find? (·.name == name) with
  | none => simp [found] at has
  | some r =>
    obtain ⟨mem,label⟩ := findDecl?_member (show findDecl? rs Record.name name = some r by rwa [findDecl?_eq])
    obtain ⟨_,present,same⟩ := embed _ mem
    rw [findDecl?_eq,label] at present
    simpa [found,present,←same.vtable] using has

theorem OwnerShape.embedded (shape : OwnerShape rs t) (embed : Inline.Embeds rs target) :
    OwnerShape target t := by
  induction shape with
  | leaf ok => exact .leaf ok
  | array _ ih => exact .array ih
  | record row plain _ ih =>
    obtain ⟨mem,name⟩ := findDecl?_member ((findDecl?_eq rs Record.name _).trans row)
    obtain ⟨dst,found,same⟩ := embed _ mem
    rw [findDecl?_eq,name] at found
    refine .record found (same.vtable.symm.trans plain) ?_
    rwa [←same.at_types]

theorem Methods.embedded (layout : Inline.Layouts rs) (embed : Inline.Embeds rs target)
    (h : Methods rs r) : Methods target r := by
  intro m seen s slot
  rcases h m seen s slot with store | bytes | shared | ⟨e,mode,ref,shape⟩ | obj
  · exact .inl store
  · exact .inr (.inl bytes)
  · right; right; left
    cases e : s.1 <;> simp only [e,Foreign.sharedInterface,Bool.false_eq_true] at shared
    all_goals exact interface_in embed shared
  · exact .inr (.inr (.inr (.inl ⟨e,mode,ref,shape.embedded embed⟩)))
  right; right; right; right
  cases e : ObjectShape.ofType rs (referent s.1)
  · simp [Object,e,Except.isOk,Except.toBool] at obj
  unfold Object
  rw [object_in embed (layout _) e]
  rfl

end ViveProofs.Cost.NativeLayout
