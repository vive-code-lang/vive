-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Groups.Member
import ViveProofs.Text.Join

/-! Renaming changes the leading field identifier. Its complete
    annotation suffix is retained, including the colon. -/
namespace ViveProofs.CoreSyntax.Schemas.Groups
open Vive.Frontend.Layouts (renameField MemberNames)

def renamed (ns : MemberNames) (w : String) :=
  let id_ := fieldName w
  String.mk ((binding ns id_).toList ++ w.toList.drop id_.length)

theorem rename_eq (ns : MemberNames) (w : String) : renameField ns w = renamed ns w := by
  have nonempty := ((Text.splitOn_iff w ':').mp rfl).nonempty
  have whole : String.intercalate ":" (w.splitOn ":") = w := Text.split_join w ':'
  have first : (w.splitOn ":").head! = fieldName w := Text.splitOn_head w ':'
  unfold renameField renamed
  cases parts : w.splitOn ":" with
  | nil => contradiction
  | cons n rest =>
    rw [parts] at first whole
    change n = fieldName w at first
    rw [←first]
    dsimp only
    cases rest with
    | nil =>
      change n = w at whole
      subst w
      simp [String.intercalate,String.intercalate.go,binding,String.length]
    | cons t ts =>
      rw [Text.intercalate_cons _ _ _ (by simp)] at whole
      rw [Text.intercalate_cons _ _ _ (by simp),←whole]
      apply String.ext
      simp [String.length,binding]

private theorem identity (w : String) :
    (fieldName w).toList ++ w.toList.drop (fieldName w).length = w.toList := by
  have eq := List.takeWhile_append_dropWhile (l := w.toList) (p := (· != ':'))
  change (fieldName w).toList ++ _ = _ at eq
  have reconstruct (a b c : List Char) (eq : a ++ b = c) : a ++ c.drop a.length = c := by
    subst c; simp
  exact reconstruct _ _ _ eq

theorem retains_word (k : binding ns (fieldName w) = fieldName w) : renamed ns w = w := by
  unfold renamed
  dsimp only
  rw [k,identity]
  rfl

theorem rename_type (valid : Header.Name x) : renameField ns (x ++ ":" ++ kind k) = binding ns x ++ ":" ++ kind k := by
  unfold renameField
  rw [split_kind valid]; rfl

end ViveProofs.CoreSyntax.Schemas.Groups
