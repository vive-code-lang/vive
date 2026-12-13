-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Constructors
import ViveProofs.Text.Fields

/-! Every physical storage type has EBNF derivations for the
    compact source and the canonical rendering, including dotted
    slice prefixes at any depth in the original spelling. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Grammar (Supplies)
open Types (applied Form)
open Text (compact)
open Vive.Core (TypeExpr IntRep IntDomain)

private theorem packed_rep (r : IntRep) : compact r.spelling = r.spelling := by
  rcases r with ⟨s,w⟩
  cases s <;> cases w <;> rfl

private theorem two (n a b : String) : applied n [a,b] = n ++ "<" ++ a ++ "," ++ b ++ ">" := by
  change n ++ "<" ++ (a ++ "," ++ b) ++ ">" = _
  simp [String.append_assoc]

private theorem three (n a b c : String) : applied n [a,b,c] = n ++ "<" ++ a ++ "," ++ b ++ "," ++ c ++ ">" := by
  change n ++ "<" ++ (a ++ "," ++ b ++ "," ++ c) ++ ">" = _
  simp [String.append_assoc]

private theorem prefix_type (rules : Supplies g constructors) (name : Header.Symbol "array") (child : Packed g storageType elem) :
    Packed g storageType (applied "array" [elem,"prefix"]) := by
  have mark : Packed g storageType "prefix" := named_type rules (.inl Types.prefixName) (args := []) (by simp)
  exact named_type rules name (by simpa using And.intro child mark)

private theorem source_range (rules : Supplies g constructors) (num : Numbers g) (r : Arithmetic.RangeAdmission xs d) :
    Packed g storageType (applied "range" (xs.map compact)) := by
  match xs with
  | [] | [_] | _::_::_::_::_ => simp [Arithmetic.RangeAdmission] at r
  | [a,b] =>
    simp only [List.map_cons,List.map_nil,two,Types.packed_int r.1,Types.packed_int r.2.1]
    exact inferred_type rules num r.1 r.2.1
  | [a,b,c] =>
    rw [show c = d.rep.spelling from r.2.2.2]
    simp only [List.map_cons,List.map_nil,three,Types.packed_int r.1,Types.packed_int r.2.1,packed_rep]
    exact interval_type rules num r.1 r.2.1 d.rep

theorem source_type (rules : Supplies g constructors) (num : Numbers g) (input : Form source t) :
    Packed g storageType (compact source) := by
  apply input.induct (P := fun src _ => Packed g storageType (compact src))
  · intro s elem size n t head count pos child
    rw [head.explicit (by decide)]
    simp only [List.map_cons,List.map_nil,two,Types.packed_nat count]
    exact array_type rules child count
  · intro s elem t head child
    rw [head.explicit (by decide)]
    exact prefix_type rules (Types.Head.name head) child
  · intro s args d head range
    rw [head.explicit (by decide)]
    exact source_range rules num range
  · intro s name args ts head kind children
    rcases head.spelling with angle | ⟨_,x,_,single,dot⟩
    · rw [angle]
      apply named_type rules (Types.Head.name head)
      intro dest mem
      obtain ⟨y,m,rfl⟩ := List.mem_map.mp mem
      obtain ⟨_,_,inc⟩ := children.left m
      exact inc
    · rw [dot]
      obtain ⟨_,_,inc⟩ := children.left (x := x) (by simp [single])
      exact dotted_type rules inc

private theorem integer_bound (n : Int) : Text.Signed (toString n) n := by
  cases n with
  | ofNat n => exact .plain (Text.Fields.natural n)
  | negSucc n => exact .minus (Text.Fields.natural (n+1))

private theorem domain (rules : Supplies g constructors) (num : Numbers g) (d : IntDomain) :
    Packed g storageType d.spelling := by
  unfold IntDomain.spelling
  split
  · exact integer_type rules num d.rep
  · exact interval_type rules num (integer_bound d.lo) (integer_bound d.hi) d.rep

theorem rendered_type (rules : Supplies g constructors) (num : Numbers g) (input : Form source t) :
    Packed g storageType t.render := by
  apply input.induct (P := fun _ t => Packed g storageType t.render)
  · intro s elem size n t _ _ _ child
    rw [TypeExpr.render]
    exact array_type rules child (Text.Fields.natural n)
  · intro s elem t head child
    rw [TypeExpr.render]
    simpa [two,String.append_assoc] using prefix_type rules (Types.Head.name head) child
  · intro s args d _ _
    rw [TypeExpr.render]
    exact domain rules num d
  · intro s n args ts head kind children
    have spelling : (TypeExpr.app n ts).render = applied n (ts.map TypeExpr.render) := by
      cases ts <;> simp [TypeExpr.render,applied,kind.1]
    rw [spelling]
    apply named_type rules (Types.Head.name head)
    intro x mem
    obtain ⟨t,m,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,_,inc⟩ := children.right m
    exact inc

end ViveProofs.CoreSyntax.Ebnf
