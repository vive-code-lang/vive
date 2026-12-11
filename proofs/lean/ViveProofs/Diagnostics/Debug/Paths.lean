-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.DebugInfo
import ViveProofs.Text.Qualified
import ViveProofs.Wire.Decimal

/-! VC-018. A compiler location contains the path followed by a
    decimal line number. Recover both even for a path containing colons.
    Archive identities map to local directories in the declared order. -/
namespace ViveProofs.Diagnostics.Debug
open Vive.Core ViveProofs.Text

theorem numeral (n : Nat) : Wire.Numeral n (toString n).toList :=
  (Wire.decimal_iff (.ofNat n) (toString n)).mpr rfl

theorem decimal (n : Nat) : (toString n).toNat? = some n := (numeral n).parse

private theorem plain_line (n : Nat) : ':' ∉ (toString n).toList := by
  intro h
  have digit := (numeral n).digits _ h
  contradiction

private theorem chars (x y : String) : (x ++ y).data = x.data ++ y.data := rfl

private theorem represent (path : String) (n : Nat) :
    s!"{path}:{n}" = path ++ String.singleton ':' ++ toString n := by
  apply String.ext
  change ((([] ++ path.data) ++ [':']) ++ (toString n).data) ++ [] = _
  simp [chars,String.singleton]

/-- The parser consumes precisely the last colon and its decimal field. -/
theorem sourceLine (path : String) (n : Nat) :
    sourceLine? s!"{path}:{n}" = if n = 0 then none else some (path,n) := by
  rw [represent,sourceLine?,splitAtLast_join (plain_line n)]
  by_cases pos : n = 0
  · simp [pos,decimal,guard]
  · simp [pos,Nat.pos_of_ne_zero pos,decimal,guard]

def source (file : String) : List (String × String) → String
  | [] => file
  | (identity,dir)::rest =>
    if file.startsWith (identity ++ "/") then dir ++ file.drop identity.length else source file rest

theorem sourcePath_eq (info : DebugInfo) (file : String) : info.sourcePath file = source file info.sourceDirs := by
  rcases info with ⟨dirs,stepping⟩
  induction dirs with
  | nil => rfl
  | cons item dirs ih =>
    rcases item with ⟨identity,dir⟩
    unfold DebugInfo.sourcePath at *
    rw [source]
    by_cases hit : file.startsWith (identity ++ "/") <;> simp [hit,List.forIn_cons] at *
    · rfl
    · exact ih

theorem sourcePath_unmatched (info : DebugInfo) (file : String)
    (absent : ∀ p ∈ info.sourceDirs, file.startsWith (p.1 ++ "/") = false) :
    info.sourcePath file = file := by
  rw [sourcePath_eq]
  generalize info.sourceDirs = dirs at *
  induction dirs with
  | nil => rfl
  | cons p dirs ih =>
    obtain ⟨here,tail⟩ := List.forall_mem_cons.mp absent
    simp [source,here,ih tail]

/-- The first archive identity that is a full directory component
    supplies the local directory. The entire relative path survives. -/
theorem sourcePath_mapped (info : DebugInfo) (identity dir relative : String)
    (order : info.sourceDirs = prior ++ (identity,dir)::after)
    (absent : ∀ p ∈ prior, (identity ++ "/" ++ relative).startsWith (p.1 ++ "/") = false) :
    info.sourcePath (identity ++ "/" ++ relative) = dir ++ "/" ++ relative := by
  rw [sourcePath_eq,order]
  clear order
  induction prior with
  | nil =>
    have hit : (identity ++ "/" ++ relative).startsWith (identity ++ "/") :=
      (startsWith_iff ..).mpr ⟨relative.data,rfl⟩
    rw [List.nil_append,source,if_pos hit]
    apply String.ext
    simp [chars,drop_eq,String.length]
  | cons p dirs ih =>
    obtain ⟨here,tail⟩ := List.forall_mem_cons.mp absent
    simp [source,here,ih tail]

end ViveProofs.Diagnostics.Debug
