-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Access

/-! Decode the first complete row and follow the original named
    selectors and inline-array indices in its logical value. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Views
open Core Reference ObjectCodec
variable {rs : List Record} {ty child leaf : Ty} {shape s : ObjectShape}
  {pr : ObjectShape.Projection} {route : ObjectCodec.Route} {v : ByteView} {i : Nat}
  {part : Part Nat} {parts : List (Part Nat)} {old item : Value} {m n : Memory}

def Selects (rs : List Record) (ty : Ty) (s : ObjectShape) (m : Memory) (v : ByteView) (i : Nat)
    (parts : List (Part Nat)) (leaf : Ty) (item : Value) :=
  ∃ x ids, ValueAt s m v i x ∧ Member rs ty parts leaf ids ∧ readFields x ids = .ok item

theorem Selects.whole : Selects rs ty s m v i [] ty item ↔ ValueAt s m v i item := by
  constructor
  · rintro ⟨_,_,old,path,hit⟩
    cases path
    cases hit
    exact old
  · exact fun h => ⟨item,[],h,.done,rfl⟩

theorem Selects.region (same : n.regions[v.region]! = m.regions[v.region]!) :
    Selects rs ty s n v i parts leaf item ↔ Selects rs ty s m v i parts leaf item := by
  simp only [Selects,ValueAt,same]

private theorem value_unique (a : ValueAt s m v i x) (b : ValueAt s m v i y) : x = y :=
  Option.some.inj (a.2.decoded.symm.trans b.2.decoded)

private theorem nested (row : Value) (xs ys : List Nat) :
    readFields row (xs++ys) = (readFields row xs >>= fun x => readFields x ys) := by
  simp only [readFields,List.foldlM_append]

theorem Selects.unique (a : Selects rs ty shape m v i parts leaf x) (b : Selects rs ty shape m v i parts leaf y) : x = y := by
  obtain ⟨_,_,root,path,read⟩ := a
  obtain ⟨_,_,other,ids,known⟩ := b
  cases value_unique root other
  cases (path.unique ids).2
  exact Except.ok.inj (read.symm.trans known)

theorem Selects.through (r : Resolved part rs ty child pr s route) (focus : Focus r.resolution m v i old) :
    Selects rs ty pr.parent m v i (part::parts) leaf item ↔
      Selects rs child s m (projection pr v i) part.place parts leaf item := by
  constructor
  · rintro ⟨_,_,other,path,read⟩
    cases value_unique focus.value other
    obtain ⟨fit,ids,tail_⟩ := r.remaining path
    obtain ⟨x,took,at_⟩ := focus.element fit
    rw [(path.unique (r.member fit tail_)).2,nested,took] at read
    exact ⟨x,ids,at_,tail_,read⟩
  · rintro ⟨x,ids,at_,tail_,read⟩
    obtain ⟨_,took,other⟩ := focus.element at_.1
    cases value_unique at_ other
    exact ⟨old,_,focus.value,r.member at_.1 tail_,by rw [nested,took]; exact read⟩

end Vive.Compiler.Correspondence.Framed.Indexed.Views
