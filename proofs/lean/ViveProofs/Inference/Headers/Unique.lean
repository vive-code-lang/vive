-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Collision
import ViveProofs.Effects.Link.Distinct
import ViveProofs.Effects.Pipeline

/-! The source-key distinctness of successful elaboration applies
    to supplied units, including physical package and editor inputs. -/
namespace ViveProofs.Inference.Headers
open Vive.Surface Vive.Surface.Elaboration
open Vive.Core.Result (bind_ok)

theorem LegalHeaders.unique (h : LegalHeaders work env ext) : UniqueNames work :=
  fun _ a _ b eq => Effects.Link.unique_array_key h.1 a b eq

theorem prepared_unique (ok : prepare work env ext ts = .ok checker) : UniqueNames work :=
  ((prepare_iff ..).mp ⟨_,ok⟩).unique

theorem checked_unique (ok : checkPrepared units env ext pub = .ok checked) : UniqueNames (workList units) := by
  unfold checkPrepared at ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,pass,_⟩ := bind_ok ok
  exact prepared_unique pass

theorem admitted_unique (ok : Effects.Admits units ext pub checked) : UniqueNames (workList units) := by
  obtain ⟨_,_,_,raw,_⟩ := ok
  exact checked_unique raw

end ViveProofs.Inference.Headers
