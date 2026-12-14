-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Nominal.Words
import ViveProofs.CoreSyntax.Physical.Nominal.Payload
import ViveProofs.Text.Trim

/-! Recover the original groups of names from the resolved payload slots.
    A bare name gets its type from the next annotated field in the same arm. -/
namespace ViveProofs.CoreSyntax.Ebnf.Nominal.Rules
open Grammar.Rule (many)
open Physical.Nominal (Slots Initialized)
open Vive.Source (groupTypes memberName)
open Vive.Core.Syntax.Variants (payloadTypes)

private def Suffix (s : String) := s = "" ∨ ∃ xs, s.toList = ':' :: xs

private theorem annotation (s : String) : Suffix (s.dropWhile (· != ':')) := by
  rw [Text.dropWhile]
  generalize s.toList = xs
  induction xs with
  | nil => exact .inl rfl
  | cons x xs ih =>
    by_cases h : x = ':'
    · subst x; exact .inr ⟨xs,by simp⟩
    · rw [List.dropWhile_cons_of_pos (p := (· != ':')) (bne_iff_ne.mpr h)]
      exact ih

private theorem bare (no : x.contains ':' = false) (post : Suffix suffix)
    (slot : Resolved.TypedSlot scope ps loc (x ++ suffix) s) (live : s.live) :
    Header.Name x ∧ suffix ≠ "" := by
  obtain ⟨head,_,label,vacant,_,_,_,split_,valid,_,_,rfl⟩ := slot
  have plain := (Text.contains_false x ':').mp no
  obtain rfl | ⟨xs,spelling⟩ := post
  · simp only [String.append_empty] at split_
    exact (plain (by rw [(Text.Delimited.two.mp split_).1]; simp)).elim
  have taken : ∀ c ∈ x.toList, c != ':' := fun c m => bne_iff_ne.mpr (fun eq => plain (eq ▸ m))
  have same := split_.initial
  change head = String.mk ((x.toList ++ suffix.toList).takeWhile (· != ':')) at same
  rw [List.takeWhile_append_of_pos taken,spelling] at same
  have headEq : head = x := by simpa using same
  have used : vacant = false := by simpa using live
  have labelEq : x = label := by
    apply String.ext
    simpa [headEq,Header.vacancy,used] using valid.2
  exact ⟨labelEq.symm ▸ valid.1,fun e => by rw [e] at spelling; contradiction⟩

theorem grouped (r : Rules g) (slots_ : Slots scope ps loc (payloadTypes ws) ss) (init : Initialized ss) :
    Written g (many payloadGroup) ws := by
  unfold payloadTypes at slots_
  split at slots_
  · exact Written.many (fun _ m => let ⟨_,_,it⟩ := slots_.left m; Written.nil.seq (r.slot it))
  unfold groupTypes at slots_
  generalize hs : (fun (x : String) (post,tail) =>
    let word := id x
    let next := if word.contains ':' then word.dropWhile (· != ':') else post
    (next,(if x.contains ':' then x else memberName x ++ post) :: tail)) = step at slots_
  suffices h : ∀ xs : List String, let row := xs.foldr step ("",[])
      Suffix row.1 ∧ ∀ {ns ss}, (∀ n ∈ ns, Header.Name (memberName n)) → (row.1 = "" → ns = []) →
        Slots scope ps loc row.2 ss → Initialized ss →
        Written g (many payloadGroup) (ns.reverse ++ xs) from
    (h ws).2 (ns := []) (by simp) (by simp) slots_ init
  intro xs
  induction xs with
  | nil =>
    refine ⟨.inl rfl,?_⟩
    intro ns _ _ end_ _ _
    rw [end_ rfl]
    exact Written.nil
  | cons x xs ih =>
    rw [List.foldr_cons]
    generalize xs.foldr step ("",[]) = row at ih ⊢
    obtain ⟨post,tail⟩ := row
    rw [←hs]
    dsimp only at ih ⊢
    constructor
    · split <;> first | exact annotation _ | exact ih.1
    intro ns ss valid _ read live
    cases read with
    | cons slot rest =>
      obtain ⟨first,more⟩ := List.forall_mem_cons.mp live
      split at slot
      · have names : Written g (many member) ns.reverse :=
          Written.many (fun n mem => memberWord (valid n (by simpa using mem)))
        have next := ih.2 (ns := []) (by simp) (by simp) rest more
        simpa [List.append_assoc] using (names.seq (r.slot slot)).more next
      · rename_i no
        have plain := (Text.contains_false x ':').mp (Bool.eq_false_iff.mpr no)
        have untyped := (Text.contains_false _ ':').mpr (mt (Grammar.Lexical.member_colon x).mpr plain)
        obtain ⟨n,notEnd⟩ := bare untyped ih.1 slot first.1
        have next := ih.2 (ns := x::ns) (List.forall_mem_cons.mpr ⟨n,valid⟩) (fun e => (notEnd e).elim) rest more
        simpa [List.append_assoc] using next

end ViveProofs.CoreSyntax.Ebnf.Nominal.Rules
