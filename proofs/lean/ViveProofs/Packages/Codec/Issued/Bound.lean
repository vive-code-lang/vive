-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Issued.Slices
import ViveProofs.Packages.Codec.Issued.Inputs
import Vive.Core.Check.ProcedureNames
import Vive.Core.Check.Visibility

namespace ViveProofs.Packages.Codec.Issued
open Vive.Core

open Admission Result

theorem Bare.read (ok : Bare d) : Select.HeaderForm d := by
  intro leaf
  rcases ok with h|empty
  · simp [h] at leaf
  · simp [Select.Printed,empty.1]

private theorem published (raw : Bare src) (sent : Admission.Publication src dst) : Bare dst := by
  rw [sent.decl]
  exact raw

theorem original (h : bindBodies p false deps memo = .ok b) (t : ScopeTrace p false deps memo b) (m : d ∈ b.locals) :
    ∃ src ∈ t.localScope.procs, Admission.Publication src d := by
  have ids := (bound_records h).2.1
  have inside : d ∈ b.source.procs := by rw [ids]; exact List.mem_append_left _ m
  rcases t.declarations _ inside with local_ | imported
  · exact local_
  · have no := bound_unique h
    rw [ids,List.map_append] at no
    have apart := (List.pairwise_append.mp no).2.2
    exact (apart d.name (List.mem_map.mpr ⟨_,m,rfl⟩) d.name (List.mem_map.mpr ⟨_,imported,rfl⟩) rfl).elim

theorem locals (given : Parsed p) (ok : bindBodies p false deps memo = .ok b) (mem : d ∈ b.locals) : Bare d := by
  obtain ⟨trace⟩ := scope_trace ok
  have start : Parsed {p with procs := trace.expanded} := by
    intro q m
    obtain ⟨x,first,run⟩ := mapM_produced trace.expand m
    exact expanded (given x first) run
  have shapes := sliced (parallel start trace.providers) trace.split
  obtain ⟨raw,made,form⟩ := original ok trace mem
  apply published _ form
  rw [(ProcedureScope.bind_lexical trace.bind).ordered] at made
  obtain ⟨prior,hit,rfl⟩ := List.mem_map.mp made
  rw [ProcedureScope.installed_shape trace.bind hit]
  exact shapes prior hit

end ViveProofs.Packages.Codec.Issued
