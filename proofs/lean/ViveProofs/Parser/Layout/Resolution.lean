-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical
import ViveProofs.Codes.Rewrite
import ViveProofs.CoreSyntax.Headers.Dimensions
import ViveProofs.Parser.Layout.Lines

/-! Resolution may replace a family label with a decimal token or
    expand a membership set. The first token of a nonempty line
    retains its source site in every successful expansion. -/
namespace ViveProofs.Parser.Layout
open Vive.Surface
open Frame.Logical.Layout (typeCounts)

private theorem carry (h : Codes.RewriteFrom codes path subset pre ts res) (ok : res = .ok result) :
    ∃ suffix, result = pre ++ suffix := by
  induction h with
  | done => cases ok; exact ⟨[],by simp⟩
  | invalid => contradiction
  | plain _ _ ih | named _ _ _ ih =>
    obtain ⟨xs,rfl⟩ := ih ok
    exact ⟨_,List.append_assoc _ _ _⟩

private theorem fragment_head {read : Frame.CodeRead} (found : Codes.fragment codes path [] first f m read = .ok xs) :
    ∃ head rest, xs = head :: rest ∧ head.toSite = first.toSite := by
  simp only [Codes.fragment, List.getLast?_nil, Option.any_none, Bool.false_eq_true, and_false, ↓reduceIte] at found
  split at found
  · contradiction
  · split at found
    · contradiction
    · split at found
      · contradiction
      · cases read <;> simp at found
        · cases found; exact ⟨_,_,rfl,rfl⟩
        · split at found
          · cases found; exact ⟨_,_,rfl,rfl⟩
          · contradiction
        · cases found; exact ⟨_,_,rfl,rfl⟩

theorem first_site (h : Codes.Rewrite codes path [] (first :: tail) (.ok result)) :
    ∃ head rest, result = head :: rest ∧ head.toSite = first.toSite := by
  cases h with
  | plain _ more =>
    obtain ⟨xs,rfl⟩ := carry more rfl
    exact ⟨_,xs,rfl,rfl⟩
  | named _ found more =>
    obtain ⟨_,_,rfl,site⟩ := fragment_head found
    obtain ⟨xs,rfl⟩ := carry more rfl
    exact ⟨_,_,rfl,site⟩

/-- Only rows selected for operand resolution can change their tokens. -/
def Resolved (codes : Frame.Codes) (path : String) (hit deeper : Bool) (kind : Frame.Logical.Layout.RowKind) (xs ys : Array Token) : Prop :=
  if hit then ∃ ts, typeCounts path codes xs deeper kind = .ok ts ∧ Codes.Rewrite codes path [] ts.toList (.ok ys.toList)
  else xs = ys

theorem resolved_iff : (if hit then typeCounts path codes xs deeper kind >>= codes.resolve path else Except.ok xs) = .ok ys ↔
    Resolved codes path hit deeper kind xs ys := by
  cases hit
  · simp [Resolved]
  · simp only [Resolved,↓reduceIte,except_bind_ok_iff]
    refine exists_congr fun ts => and_congr_right fun _ => ?_
    rw [← Codes.resolve_iff]
    cases codes.resolve path ts <;> simp [Except.map]

open CoreSyntax.Headers.Dimensions in
private theorem count_head (pos : 0 < (xs : Array Token).size) (ok : typeCounts path codes xs deeper kind = .ok ts) :
    ts[0]? = some xs[0] := by
  unfold typeCounts at ok
  split at ok
  · cases ok
    exact Array.getElem?_eq_getElem pos
  · rw [← substitute_ok ok]
    apply kept (Array.getElem?_eq_getElem pos)
    intro u mem
    obtain ⟨_,eq,_⟩ := candidates xs u mem
    omega

theorem Resolved.head (h : Resolved codes path hit deeper kind xs ys) (pos : 0 < xs.size) :
    0 < ys.size ∧ ys[0]!.toSite = xs[0]!.toSite := by
  cases hit
  · cases h
    exact ⟨pos,rfl⟩
  · obtain ⟨ts,ok,h⟩ := h
    obtain ⟨live,same⟩ := Array.getElem?_eq_some_iff.mp (count_head pos ok)
    rw [show ts.toList = ts[0] :: ts.toList.drop 1 from List.drop_eq_getElem_cons live,
      show ts[0] = xs[0] from same] at h
    obtain ⟨y,rest,e,site⟩ := first_site h
    have same : ys = (y :: rest).toArray := congrArg List.toArray e
    simp [same,site,getElem!_pos xs 0 pos]

theorem Resolved.origin (raw : Line ts i j) (live : i+1 < ts.size)
    (h : Resolved codes path hit deeper kind (ts.extract i j) line) : 0 < line.size ∧ line[0]!.toSite = ts[i]!.toSite := by
  have bound := raw.bound
  have step := raw.progress live
  have pos : 0 < (ts.extract i j).size := by simp; omega
  have inside : i < ts.size := by omega
  obtain ⟨nonempty,eq⟩ := h.head pos
  refine ⟨nonempty,?_⟩
  simpa [getElem!_pos (ts.extract i j) 0 pos,getElem!_pos ts i inside] using eq

end ViveProofs.Parser.Layout
