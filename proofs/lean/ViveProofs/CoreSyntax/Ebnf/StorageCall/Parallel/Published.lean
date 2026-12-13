-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel.Body
import ViveProofs.CoreSyntax.Policy.Binding.Grants

/-! Follow all three invocations of a lexical parallel pair in
    a selected physical worker up to their checked instructions.
    The worker interface derives from public compiler admission. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel
open Vive.Core (Proc Line Slot)
open Vive.Frontend (parallelInputs)
open CoreSyntax.Linked (AuthoredWorker BodyRead locatedBody locatedRow)
open Policy.Binding (Published Selector Single)
open Vive.Core.Parallel.Grant (requested)

theorem generated (h : Schemas.Groups.Generated name_) : ¬Call.grant name_ := by
  rcases h with ok | ⟨k,_,rfl⟩
  · exact allowed ok
  exact fun h => Bool.noConfusion h

theorem prepared (w : AuthoredWorker ms v m d p) : Physical p := fun _ hit => generated (w.argumentName hit)

theorem read_pair {i : Nat} (h : AuthoredWorker ms v m d p) (hit : h.declaration.body[i]? = some ln)
    (ws : (Vive.Source.statement ln.words).2 = "parallel" :: w.words) (lay : Layout w.words w) (same : Unchanged (v.byteFields h.input) w) :
    ∃ gate, ∀ pos : Position, ∃ row, h.assigned i (gate+pos.index) row ∧
      p.body[gate+pos.index]? = some row ∧ Given row (pos.input w) := by
  obtain ⟨_,_,_,r,hdr⟩ := h.typed.header
  unfold BodyRead at r
  rw [←hdr] at r
  have src : (locatedBody h.input.path h.declaration)[i]? = some (locatedRow h.input.path h.declaration i ln) := by simp [hit]
  have slots := prepared h
  change Physical (Body.header p) at slots
  obtain ⟨s,_,placed⟩ := read_at src ws lay same slots r
  exact ⟨s.proc.body.size,placed⟩

structure Issued (p : Published raw g proc) (line : Line) (w : Worker) where
  invocation : Vive.Source.Invocation
  call_ : line.content = .invoke invocation
  target : invocation.target = w.name
  route : Selector p line invocation
  grants : requested p.worker.proc route.route.pc = Call.grants w.args

theorem Given.issued (given : Given line w) {pc : Nat} (p : Published raw g proc) (hit : proc.body[pc]? = some line) :
    Nonempty (Issued p line w) := by
  obtain ⟨inv,read_,name_,grants,edge⟩ := given
  obtain ⟨r⟩ := p.selectors hit (by rw [read_]; rfl) edge
  exact ⟨⟨inv,read_,name_,r,r.grants.trans grants⟩⟩

theorem published {i : Nat} (src : Policy.Binding.Worker ms ds g m d)
    (single : Single src.source) (hit : src.authored.declaration.body[i]? = some ln)
    (ws : (Vive.Source.statement ln.words).2 = "parallel" :: w.words) (lay : Layout w.words w)
    (same : Unchanged (src.vocabulary.byteFields src.authored.input) w) :
    ∃ p : Published ds.program g src.source, ∃ gate, ∀ pos : Position, ∃ row,
      src.authored.assigned i (gate+pos.index) row ∧ src.source.body[gate+pos.index]? = some row ∧
      Nonempty (Issued p row (pos.input w)) := by
  obtain ⟨p⟩ := src.selected single
  obtain ⟨gate,all⟩ := read_pair src.authored hit ws lay same
  refine ⟨p,gate,fun pos => ?_⟩
  obtain ⟨row,addr,ix,call_⟩ := all pos
  exact ⟨row,addr,ix,call_.issued p ix⟩

end ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel
