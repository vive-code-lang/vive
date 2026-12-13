-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel.Substitution

/-! Every selected worker gives a receipt for each lexical parallel
    arm. It recovers the actual checked call PC, its source location,
    and the exact selector list, including both outcomes on the right. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel
open Vive.Core (Proc Line Slot)
open Vive.Frontend (parallelInputs)
open Vive.Source (statement)
open Vive.Frontend (locatedLine)
open CoreSyntax.Linked (AuthoredWorker)
open Policy.Binding (Published Selector Single)
open Vive.Core.Parallel.Grant (requested)

structure Origin (src : Policy.Binding.Worker ms ds g m d) (p : Published ds.program g src.source)
    (ln : Vive.Source.Line) (i pc : Nat) (w : Worker) where
  row : Line
  original : d.body[i]? = some ln
  assigned : src.authored.assigned i pc row
  sent : src.source.body[pc]? = some row
  issue : Issued p row w

theorem Origin.location {s : Policy.Binding.Worker ms ds g m d} {p : Published ds.program g s.source} (o : Origin s p ln i pc w) :
    o.issue.route.route.row.location = (locatedLine (m.file.getD "") ln).location := by
  obtain ⟨x,hit,eq,_⟩ := s.authored.site o.assigned
  rw [Option.some.inj (hit.symm.trans o.original)] at eq
  exact o.issue.route.location.trans eq

theorem original {i : Nat} (src : Policy.Binding.Worker ms ds g m d)
    (p : Published ds.program g src.source) (hit : d.body[i]? = some ln)
    (ws : (statement ln.words).2 = "parallel" :: w.words) (lay : Layout w.words w)
    (unchanged : Unchanged (src.vocabulary.byteFields src.authored.input) w) :
    ∃ gate, ∀ pos : Position, Nonempty (Origin src p ln i (gate+pos.index) (pos.input w)) := by
  obtain ⟨row,u,ix,_,form,rev⟩ := revise src.authored hit ws lay
  obtain ⟨gate,all⟩ := read_pair src.authored ix form (rev.layout lay) (rev.unchanged unchanged)
  refine ⟨gate,fun pos => ?_⟩
  obtain ⟨line,addr,sent,given⟩ := all pos
  obtain ⟨issue⟩ := (rev.given pos given).issued p sent
  exact ⟨⟨line,hit,addr,sent,issue⟩⟩

theorem selected (src : Policy.Binding.Worker ms ds g m d) (single : Single src.source) :
    ∃ p : Published ds.program g src.source, ∀ (i : Nat) (ln : Vive.Source.Line) (w : Pair),
      d.body[i]? = some ln → (statement ln.words).2 = "parallel" :: w.words → Layout w.words w →
      Unchanged (src.vocabulary.byteFields src.authored.input) w →
      ∃ gate, ∀ pos : Position, Nonempty (Origin src p ln i (gate+pos.index) (pos.input w)) := by
  obtain ⟨p⟩ := src.selected single
  exact ⟨p,fun _ _ _ => original src p⟩

end ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel
