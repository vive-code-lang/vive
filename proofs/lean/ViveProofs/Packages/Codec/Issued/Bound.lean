-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Issued.Slices
import ViveProofs.Packages.Codec.Issued.Inputs
import Vive.Core.Check.ProcedureNames
import Vive.Core.Check.Visibility

namespace ViveProofs.Packages.Codec.Issued
open Vive.Core

open Admission Result

structure Form (d : Proc) : Prop where
  foreign : Bare d
  resolved : d.floatFamily = false

theorem Form.read (ok : Form d) : Select.HeaderForm d := by
  intro keeps
  rcases keeps with leaf | ⟨_,floating⟩
  · rcases ok.foreign with h|empty
    · simp [h] at leaf
    · simp [Select.Printed,empty.1]
  · rw [ok.resolved] at floating
    contradiction

private theorem floating (raw : Bare d) (ok : Check.floatImplementations scope d = .ok vs) (hit : v ∈ vs) : Form v := by
  unfold Check.floatImplementations at ok
  obtain ⟨_,_,more⟩ := bind_ok ok
  obtain ⟨_,rows,done⟩ := bind_ok more
  cases done
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
  refine ⟨?_,rfl⟩
  rcases raw with leaf|empty
  · exact .inl leaf
  rw [empty.1] at rows
  cases rows; exact .inr ⟨rfl,empty.2⟩

private theorem published (raw : Bare src) (sent : Admission.Publication scope src dst) : Form dst := by
  cases sent with
  | ordinary kind decl => rw [decl]; exact ⟨raw,Bool.eq_false_iff.mpr kind⟩
  | family _ _ ran found => exact floating raw ran found

private theorem original (h : bindBodies p false deps memo = .ok b) (t : ScopeTrace p false deps memo b) (m : d ∈ b.locals) :
    ∃ src ∈ t.localScope.procs, Admission.Publication b.scope src d := by
  have ids := (bound_records h).2.1
  have inside : d ∈ b.source.procs := by rw [ids]; exact List.mem_append_left _ m
  rcases t.declarations _ inside with local_ | imported
  · exact local_
  · have no := bound_unique h
    rw [ids,List.map_append] at no
    have apart := (List.pairwise_append.mp no).2.2
    exact (apart d.name (List.mem_map.mpr ⟨_,m,rfl⟩) d.name (List.mem_map.mpr ⟨_,imported,rfl⟩) rfl).elim

theorem locals (given : Parsed p) (ok : bindBodies p false deps memo = .ok b) (mem : d ∈ b.locals) : Form d := by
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
