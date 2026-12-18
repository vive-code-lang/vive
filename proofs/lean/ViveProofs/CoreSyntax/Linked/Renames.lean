-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.FileNames
import ViveProofs.CoreSyntax.Layouts.Order

namespace ViveProofs.CoreSyntax.Linked
open Vive.Source (FileNames Module Declaration workerOperand?)

/-- A successful module link preserves the source file and transforms each
    declaration at its original ordinal using the same lexical bindings. -/
theorem link_rows {names : FileNames} (linked : names.link unit calls = .ok out) :
    out.file = unit.file ∧ Layouts.Matches (fun a b => names.linkDeclaration calls a = .ok b)
      unit.declarations.toList out.declarations.toList := by
  simp only [FileNames.link,Header.bind_iff,pure,Except.pure,Except.ok.injEq] at linked
  obtain ⟨_,mapped,rfl⟩ := linked
  exact ⟨rfl,Layouts.Matches.array (fun _ _ h => h) mapped⟩

private theorem worker_late (h : workerOperand? words = some i) : 2 ≤ i := by
  unfold workerOperand? Vive.Source.headerTarget? at h
  dsimp only at h
  repeat' first | split at h <;> try simp only [pure_bind] at h | contradiction | (cases h; omega)

/-- Linkage changes only the selected header worker, never the header kind. -/
theorem delegated {resolve : String → Except String String} {d out : Declaration}
    (run : d.mapCallback resolve = .ok out) : out = d ∨
    ∃ i n target, workerOperand? d.header.words = some i ∧ d.header.words[i]? = some n ∧
      resolve n = .ok target ∧ 2 ≤ i ∧
      out = {d with header := {d.header with content := .text (d.header.words.set i target)}} := by
  unfold Declaration.mapCallback at run
  dsimp only at run
  split at run <;> try {cases run; exact .inl rfl}
  rename_i i slot
  split at run <;> try {cases run; exact .inl rfl}
  rename_i n pick
  cases hit : resolve n <;> rw [hit] at run
  · contradiction
  cases run
  exact .inr ⟨i,n,_,slot,pick,hit,worker_late slot,rfl⟩

end ViveProofs.CoreSyntax.Linked
