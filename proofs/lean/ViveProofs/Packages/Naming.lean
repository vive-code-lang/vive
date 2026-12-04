-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower.Concrete
import ViveProofs.Text.Prefix
import ViveProofs.Wire.Decimal

/-! A root keeps its name, including a name resembling a generated
    worker. Every other instance takes a distinct decimal index. -/
namespace ViveProofs.Packages.Naming
open Vive.Core KeyLower

private theorem one_more (xs ys : List Char) :
    xs ≠ '_' :: (xs.takeWhile (· == '_') ++ ys) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases eq : x = '_'
    · subst x; simpa using ih
    · simp [eq]

theorem fresh (entry : String) : ¬entry.startsWith (freshPrefix entry) := by
  let stem := "__vive_"
  unfold freshPrefix
  dsimp only
  split
  · rename_i hit
    obtain ⟨xs,original⟩ := (Text.startsWith_iff entry stem).mp hit
    intro conflict
    obtain ⟨ys,result⟩ := (Text.startsWith_iff _ _).mp conflict
    change entry.toList = (stem.toList ++ ('_' :: (entry.toList.drop stem.toList.length).takeWhile (· == '_'))) ++ ys at result
    rw [original,List.append_assoc,List.drop_left] at result
    exact one_more xs ys (List.append_cancel_left result)
  · assumption

private def leading (s : List Char) := s.takeWhile (· == '_')

private theorem underlines (s : List Char) : leading s = List.replicate (leading s).length '_' := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    by_cases same : x = '_'
    · simpa [leading,same,List.replicate_succ] using congrArg ('_' :: ·) ih
    · simp [leading,same]

private theorem shorter (s : List Char) (j : Nat) (le : j ≤ (leading s).length) :
    ∃ rest, s = List.replicate j '_' ++ rest := by
  induction j generalizing s with
  | zero => exact ⟨s,rfl⟩
  | succ k ih =>
    cases s with
    | nil => simp [leading] at le
    | cons x xs =>
      by_cases same : x = '_'
      · obtain ⟨ys,eq⟩ := ih xs (by simpa [leading,same] using le)
        exact ⟨ys,by simp [same,eq,List.replicate_succ]⟩
      · simp [leading,same] at le

def extension (n : Nat) := "__vive_" ++ String.mk (List.replicate n '_')

/-- The result is the first candidate of the repeated prefix test. -/
theorem shortest (entry : String) :
    ∃ n, freshPrefix entry = extension n ∧ ¬entry.startsWith (extension n) ∧
      ∀ k < n, entry.startsWith (extension k) := by
  let stem := "__vive_"
  by_cases starts : entry.startsWith stem
  · obtain ⟨xs,e⟩ := (Text.startsWith_iff _ _).mp starts
    let n := (leading xs).length
    have result : freshPrefix entry = extension (n+1) := by
      simp only [freshPrefix,show entry.startsWith "__vive_" = true from starts,↓reduceIte,extension]
      change stem ++ String.mk ('_' :: leading (entry.toList.drop stem.toList.length)) =
        stem ++ String.mk (List.replicate (n+1) '_')
      rw [e,List.drop_left,underlines xs,List.replicate_succ]
    refine ⟨n+1,result,result ▸ fresh entry,?_⟩
    intro k le
    obtain ⟨rest,hit⟩ := shorter xs k (Nat.le_of_lt_succ le)
    rw [Text.startsWith_iff]
    refine ⟨rest,?_⟩
    change entry.toList = (stem.toList ++ List.replicate k '_') ++ rest
    rw [e,hit,List.append_assoc]
  · have zero : extension 0 = stem := by simp [extension,stem]
    refine ⟨0,?_,by simpa [zero] using starts,by simp⟩
    simp [freshPrefix,show ¬entry.startsWith "__vive_" from starts,zero,stem]

private theorem prefix_joined (s t : String) : (s ++ t).startsWith s := by
  rw [Text.startsWith_iff]
  exact ⟨t.toList,rfl⟩

theorem apart (entry rest : String) : freshPrefix entry ++ rest ≠ entry := by
  intro eq
  have conflict := prefix_joined (freshPrefix entry) rest
  rw [eq] at conflict
  exact fresh entry conflict

def instanceName (entry : String) (i : Nat) := freshPrefix entry ++ "proc_" ++ toString i

theorem instance_apart (entry : String) (i : Nat) : instanceName entry i ≠ entry := by
  dsimp only [instanceName]
  rw [String.append_assoc]
  exact apart entry ("proc_" ++ toString i)

theorem decimal (eq : toString (i : Nat) = toString (j : Nat)) : i = j := by
  change toString (Int.ofNat i) = toString (Int.ofNat j) at eq
  have got := congrArg String.toInt? eq
  simpa only [Wire.parse_rendered,Option.some.injEq,Int.ofNat.injEq] using got

private theorem cancel (a b c : String) (h : a ++ b = a ++ c) : b = c := by
  have lists : a.toList ++ b.toList = a.toList ++ c.toList := congrArg String.toList h
  exact String.ext (List.append_cancel_left lists)

theorem instance_inj (eq : instanceName entry i = instanceName entry j) : i = j :=
  decimal (cancel (freshPrefix entry ++ "proc_") (toString i) (toString j) eq)

private def assign (entry : String) (k : Nat) (i : ProcInstance) :=
  (i, if i == ⟨entry,[]⟩ then entry else instanceName entry k)

private theorem distinct (entry : String) (xs : List ProcInstance) (h : xs.Nodup) :
    ((xs.mapIdx (assign entry)).map Prod.snd).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  have li : i < xs.length := by simpa using hi
  have lj : j < xs.length := by simpa using hj
  have ne : xs[i] ≠ xs[j] := List.pairwise_iff_getElem.mp h i j li lj lt
  simp only [List.getElem_map,List.getElem_mapIdx,assign,beq_iff_eq]
  split <;> split
  · rename_i left right
    exact False.elim (ne ((eq_of_beq left).trans (eq_of_beq right).symm))
  · exact Ne.symm (instance_apart entry j)
  · exact instance_apart entry i
  · exact fun eq => Nat.ne_of_lt lt (instance_inj eq)

theorem numbered (h : ConcreteImage.build p entry xs requests imageLayout = .ok image) (nodup : xs.Nodup) :
    (image.named.map Prod.snd).Nodup := by
  obtain ⟨_,_,rest⟩ := Result.bind_ok h
  obtain ⟨_,_,done⟩ := Result.bind_ok rest
  cases done
  exact distinct entry xs nodup

end ViveProofs.Packages.Naming
