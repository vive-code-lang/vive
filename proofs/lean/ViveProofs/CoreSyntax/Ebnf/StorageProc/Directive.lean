-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageProc.Alignment
import ViveProofs.CoreSyntax.Ebnf.StorageProc.Shapes
import ViveProofs.Grammar.Search

/-! A locals directive groups its complete slot list into one
    clause terminal. Tabulation and staging use whole words. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageProc

def printed (ws : List String) := ws ++ ["\n"]

def arguments : List String → List (List String)
  | "locals" :: names => [["locals"],names,["\n"]]
  | words => atoms (printed words)

theorem argument_words (ws : List String) : (arguments ws).flatten = printed ws := by
  have exact_ (xs : List String) : (atoms xs).flatten = xs := (atoms_spec xs).2
  unfold arguments; split <;> simp [printed,exact_]

def Directive (g : Grammar.Rules) (ws : List String) :=
  Grouped g (.ref "storage-directive") (arguments ws)

instance : Decidable (Directive g ws) := by unfold Directive; infer_instance

theorem Directive.written (x : Directive g ws) : Represented g (.ref "storage-directive") (printed ws) :=
  argument_words ws ▸ Represented.ofGroups x

end ViveProofs.CoreSyntax.Ebnf.StorageProc
