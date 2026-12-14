-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Authored.Spelling
import ViveProofs.CoreSyntax.StorageOp.Scope
import ViveProofs.Text.Join

/-! Projection appends a declared member to the parent's path.
    Each resulting place is a sequence of identifiers or has
    a private prefix introduced by the body reader. -/
namespace ViveProofs.CoreSyntax.StorageOp.Prepared
open Header (Name)

def Spelling (n : String) := Place n ∨ Authored.Private n

theorem public_ (h : Authored.Original n) : Spelling n := h.imp_left fun name => .inl (.inl name)

theorem Spelling.place (h : Spelling n) (w : Authored.Token n) : Place n :=
  h.elim id (fun p => (p.unwritten w).elim)

theorem nodot (h : Name n) : '.' ∉ n.toList :=
  h.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)

theorem project (h : Place n) (field : Name k) : Path (n ++ "." ++ k) := by
  have end_ : (n ++ "." ++ k).splitOn "." = n.splitOn "." ++ [k] := Text.split_last _ '.' (nodot field)
  unfold Path Parts
  rw [end_]
  rcases h with name | ⟨len,root,parts⟩
  · have clean : '.' ∉ n.toList := name.excludes
      (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide) (by decide)
    have single : n.splitOn "." = [n] := (Text.splitOn_iff n '.').mpr (.last clean)
    simp [single,name,field]
  · generalize n.splitOn "." = xs at len root parts ⊢
    cases xs with
    | nil => simp at len
    | cons base rest =>
      exact ⟨by simp,root,List.forall_mem_append.mpr ⟨parts,by simp [field]⟩⟩

theorem Spelling.child (h : Spelling n) (field : Name k) : Spelling (n ++ "." ++ k) :=
  h.imp (fun q => .inr (project q field)) (fun p => (p.append ".").append k)

end ViveProofs.CoreSyntax.StorageOp.Prepared
