-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Positions.Arms

/-! Field selection extracts exactly the corresponding vector
    from an encoded record or a tagged and padded payload. -/
namespace ViveProofs.Surface.Layout.Positions
open Vive.Surface Vive.Surface.Layout

/-- One value vector of the prescribed width per declared field. -/
inductive Segments {α : Type} (e : TypeEnv) : List Spec → List (List α) → Prop
  | nil : Segments e [] []
  | cons {f : Spec} {part : List α} {fs : List Spec} {xs : List (List α)} (size : part.length = e.width f.2) (rest : Segments e fs xs) : Segments e (f::fs) (part::xs)

theorem Segments.width (h : Segments e fs xs) : xs.flatten.length = weight e fs := by
  induction h with
  | nil => rfl
  | cons size _ ih => simp only [List.flatten_cons,List.length_append,size,weight,ih]

theorem extract (p chunk tail : List α) (f : Field) (offset : f.offset = p.length) (fit : f.width = chunk.length) :
    (f.select (p ++ chunk ++ tail).toArray).toList = chunk := by
  simp only [Field.select,offset,fit,Array.toList_extract,List.toList_toArray,List.extract,
    Nat.add_sub_cancel_left,List.append_assoc,List.drop_left,List.take_left]

theorem Segments.pick {xs : List (List α)} {i : Nat} {f : Field} (h : Segments e fs xs)
    (hit : (placed e start fs)[i]? = some f) (pre : List α) (size : pre.length = start) (post : List α) :
    ∃ part, xs[i]? = some part ∧ (f.select (pre ++ xs.flatten ++ post).toArray).toList = part := by
  induction h generalizing start i pre with
  | nil => simp [placed] at hit
  | @cons row a fs xs fit _ ih =>
    cases i with
    | zero =>
      cases Option.some.inj hit
      refine ⟨a,rfl,?_⟩
      simpa only [List.flatten_cons,List.append_assoc] using
        extract pre a (xs.flatten ++ post) (field e start row) size.symm fit.symm
    | succ i =>
      obtain ⟨part,has,sel⟩ := ih hit (pre ++ a) (by simp [size,fit])
      exact ⟨part,has,by simpa only [List.flatten_cons,List.append_assoc] using sel⟩

/-- Projecting the i-th field from a concatenated record selects its
    own word vector, with its original order. -/
theorem Segments.record {xs : List (List α)} {i : Nat} {f : Field} (h : Segments e (e.fields ty).toList xs)
    (hit : (recordFields e ty)[i]? = some f) :
    ∃ part, xs[i]? = some part ∧ (f.select xs.flatten.toArray).toList = part := by
  change (fieldsAt e 0 (e.fields ty))[i]? = _ at hit
  rw [←Array.getElem?_toList,fields] at hit
  simpa only [List.nil_append,List.append_nil] using h.pick hit [] rfl []

theorem Segments.variant {v : String × Array Ty} {xs : List (List α)} {i : Nat} {f : Field}
    (h : Segments e (numbered v.2).toList xs) (hit : (branch e ord v).fields[i]? = some f)
    (tag : α) (padding : List α) :
    ∃ part, xs[i]? = some part ∧ (f.select (tag :: xs.flatten ++ padding).toArray).toList = part := by
  change (fieldsAt e 1 (numbered v.2))[i]? = _ at hit
  rw [←Array.getElem?_toList,fields] at hit
  exact h.pick hit [tag] rfl padding

end ViveProofs.Surface.Layout.Positions
