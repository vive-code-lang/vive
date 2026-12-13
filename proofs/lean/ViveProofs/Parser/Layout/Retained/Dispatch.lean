-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Sources.Readers
import ViveProofs.Parser.Layout.Retained.Capture
import ViveProofs.Compiler.Catalog

/-! A successful read with logical exits selects a retained logical
    definition. Window selection can redirect the lookup to an
    original worker and attach a projection to its source. -/
namespace ViveProofs.Parser.Layout.Retained
open Vive.Compiler.Correspondence
open Vive.Core (Result)
open Vive.Core.Result (bind_ok)

def Logical (s : Frame.Source) := s.body.logical.isSome = true

def Requested (key : String) (s : Frame.Source) (proc : String) :=
  proc = key ∨ ∃ b d, s.slice? = some b ∧ b.original? = some d ∧ d.name = proc

/-- The slice lowering can produce a worker with no lexical original.
    Its catalog entry contains the projection and an empty body. -/
def Synthetic (s : Frame.Source) :=
  ∃ b : Slices.Projection, b.original? = none ∧
    s = {signature := default,body := {tokens := #[]},slice? := some b,params := b.worker.params}

theorem Synthetic.physical (h : Synthetic s) : s.body.logical = none := by
  obtain ⟨_,_,rfl⟩ := h
  rfl

theorem projection_origin {fetch : Vive.Core.Proc → SourceLookup → Result (Option Authored)}
    (ok : withProjection index q fetch = .ok (some (.framed s))) :
    Synthetic s ∨ ∃ proc lookup worker, Requested q.decl.name s proc.name ∧ bare worker = bare s ∧
      lookup.origin = q.decl.origin ∧ fetch proc lookup = .ok (some (.framed worker)) := by
  unfold withProjection at ok
  split at ok
  · rename_i b has
    split at ok
    · rename_i original backed
      obtain ⟨item,hit,ok⟩ := bind_ok ok
      split at ok
      · rename_i worker
        cases ok
        exact .inr ⟨_,_,worker,.inr ⟨b,original,rfl,backed,rfl⟩,rfl,rfl,hit⟩
      · cases ok
      · cases ok
    · rename_i absent
      cases ok
      have empty : b.original? = none := by
        cases eq : b.original? with
        | none => rfl
        | some p => exact (absent p eq).elim
      exact .inl ⟨b,empty,rfl⟩
  · exact .inr ⟨_,_,s,.inl rfl,rfl,rfl,ok⟩

end ViveProofs.Parser.Layout.Retained
