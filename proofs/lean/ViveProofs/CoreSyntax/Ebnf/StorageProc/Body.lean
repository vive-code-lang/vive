-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageProc.Row

/-! The leading directive rows end at the first labeled or
    executable row. Each physical row contributes its own newline. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageProc
open Grammar (Rules)

def directiveHeads := ["locals","tabulate","stage"]

def starts (ws : List String) := directiveHeads.contains (ws.headD "")

def Contents (g : Rules) (rows : List (List String)) :=
  (∀ x ∈ rows.takeWhile starts, Directive g x) ∧ (∀ x ∈ rows.dropWhile starts, Row g x)

instance : Decidable (Contents g rows) := by unfold Contents; infer_instance

theorem Link.body (s : Link g) (h : Contents g rows) :
    Represented g (.ref "storage-body") (rows.flatMap printed) := by
  have initial := Represented.repeated (rows.takeWhile starts) printed (fun x m => (h.1 x m).written)
  have next := Represented.repeated (rows.dropWhile starts) printed (fun x m => Represented.ofWords (s.row (h.2 x m)))
  have all := initial.seq next
  rw [←List.flatMap_append,List.takeWhile_append_dropWhile] at all
  exact Represented.ref (s.forms "storage-body" StorageProc.body (by simp [shapes])) all

end ViveProofs.CoreSyntax.Ebnf.StorageProc
