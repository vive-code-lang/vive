-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Call.Permissions
import ViveProofs.CoreSyntax.Types.Expression
import ViveProofs.Text.Suffix

/-! A call policy forms one lexical word. Its brackets enclose
    either an empty policy or an ordered list of comma-separated
    permits selected against the same operand list. -/
namespace ViveProofs.CoreSyntax.Call.Permissions
open Vive.Core.Effects (Permit parseLimit parsePermit)

def enclosed (word body : String) := word.toList = "call.permit[".toList ++ body.toList ++ [']']

theorem encloses (word : String) :
    (word.startsWith "call.permit[" && word.endsWith "]") ↔ ∃ body, enclosed word body := by
  rw [Bool.and_eq_true_iff,Text.startsWith_iff,Text.endsWith_iff]
  constructor
  · rintro ⟨⟨tail,s⟩,⟨pre,e⟩⟩
    have last := congrArg List.getLast? (s.symm.trans e)
    rcases List.eq_nil_or_concat tail with rfl | ⟨chars,c,rfl⟩
    · simp [String.toList] at last
    · rw [List.concat_eq_append] at s last
      have close : c = ']' := by
        change ("call.permit[".toList ++ (chars ++ [c])).getLast? = (pre ++ [']']).getLast? at last
        rw [←List.append_assoc] at last
        simpa only [List.getLast?_append,List.getLast?_singleton,Option.some_or,Option.some.injEq] using last
      exact ⟨String.mk chars,by simpa [enclosed,close,List.append_assoc] using s⟩
  · rintro ⟨body,s⟩
    exact ⟨⟨body.toList ++ [']'],by simpa [enclosed,List.append_assoc] using s⟩,
      ⟨"call.permit[".toList ++ body.toList,s⟩⟩

theorem enclosed.inside (h : enclosed word body) : (word.drop 12).dropRight 1 = body := by
  have tail : (word.drop 12).toList = body.toList ++ [']'] := by
    change (word.drop 12).data = _
    rw [Text.drop_eq]
    change word.toList.drop 12 = _
    rw [h,List.append_assoc]
    rfl
  exact Text.dropRight_of_append tail

inductive Contents (names : List String) : String → List Permit → Prop where
  | empty : Contents names "" []
  | items (some_ : text.toList ≠ []) (parts : Text.Delimited ',' text.toList words)
      (members : Types.Each (Member names) words ps) : Contents names text ps

def Limits (names : List String) (word : String) (ps : List Permit) :=
  ∃ body, enclosed word body ∧ Contents names body ps

private theorem members_iff : words.mapM (parsePermit names) = .ok ps ↔ Types.Each (Member names) words ps := by
  rw [Types.each_iff]
  exact ⟨fun e => e.imp (fun _ _ _ => permit_iff.mp),fun e => e.imp (fun _ _ _ => permit_iff.mpr)⟩

private theorem empty {body : String} (h : body.isEmpty = true) : body = "" := by
  apply String.ext
  by_cases e : body.toList = []
  · exact e
  rw [(Text.filled body).mpr e] at h
  cases h

theorem limit_iff : parseLimit word names = .ok ps ↔ Limits names word ps := by
  unfold parseLimit
  dsimp only
  constructor
  · intro h
    by_cases ok : (word.startsWith "call.permit[" && word.endsWith "]") = true
    case neg =>
      rw [if_neg ok] at h
      cases h
    rw [if_pos ok] at h
    obtain ⟨body,bounds⟩ := (encloses word).mp ok
    rw [bounds.inside] at h
    refine ⟨body,bounds,?_⟩
    split at h
    · rename_i h'
      obtain rfl := empty h'
      cases h
      exact .empty
    · rename_i ne
      exact .items ((Text.filled _).mp (Bool.eq_false_iff.mpr ne))
        ((Text.splitOn_iff _ ',').mp rfl) (members_iff.mp h)
  · rintro ⟨body,bounds,h⟩
    rw [if_pos ((encloses word).mpr ⟨body,bounds⟩),bounds.inside]
    cases h with
    | empty => rfl
    | items some_ parts members =>
      have filled := (Text.filled _).mpr some_
      rename_i words
      have fields : body.splitOn "," = words := (Text.splitOn_iff _ ',').mpr parts
      rw [filled,if_neg Bool.false_ne_true,fields]
      exact members_iff.mpr members

end ViveProofs.CoreSyntax.Call.Permissions
