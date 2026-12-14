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

def Requested (key : String) (s : Frame.Source) (proc : String) :=
  proc = key ∨ ∃ b d raw, s.slice? = some b ∧ b.original? = some d ∧
    b.source.scope.resolve d.origin d.name = .ok raw ∧ raw.name = proc

/-- The slice lowering can produce a worker with no lexical original.
    Its catalog entry contains the projection and an empty body. -/
def Synthetic (s : Frame.Source) :=
  ∃ b : Slices.Projection, b.original? = none ∧
    s = {signature := default,body := default,slice? := some b,params := b.worker.params}

theorem projection_origin {fetch : Vive.Core.Proc → SourceLookup → Result (Option Recorded)}
    (ok : withProjection index q fetch = .ok (some s)) :
    Synthetic s.source ∨ ∃ proc lookup worker, Requested q.decl.name s.source proc.name ∧ bare worker.source = bare s.source ∧
      lookup.origin = q.decl.origin ∧ fetch proc lookup = .ok (some worker) := by
  unfold withProjection at ok
  split at ok
  · rename_i b has
    split at ok
    · rename_i original backed
      obtain ⟨raw,selected,ok⟩ := bind_ok ok
      obtain ⟨item,hit,ok⟩ := bind_ok ok
      cases item with
      | none => cases ok
      | some worker =>
        cases ok
        exact .inr ⟨{original with name := raw.name},.projected q.decl.origin b,worker,
          .inr ⟨b,original,raw,rfl,backed,selected,rfl⟩,rfl,rfl,hit⟩
    · rename_i absent
      cases ok
      have empty : b.original? = none := by
        cases eq : b.original? with
        | none => rfl
        | some p => exact (absent p eq).elim
      exact .inl ⟨b,empty,rfl⟩
  · exact .inr ⟨_,_,s,.inl rfl,rfl,rfl,ok⟩

end ViveProofs.Parser.Layout.Retained
