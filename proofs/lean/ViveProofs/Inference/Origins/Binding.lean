-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Solver

/-! A binding records its own token, and a reference records the nearest visible declaration. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

theorem lookup_at {t : Token} (use : refers r bs t) : Checks r bs (lookup t) := by
  unfold lookup
  apply Relates.bind (track_ok t.toSite)
  intro _
  constructor
  intro q x z h good
  obtain ⟨_,_,read,h⟩ := (reads_bind ..).mp h
  cases read
  split at h
  · rename_i l found
    split at h
    · cases h
    cases h
    exact ⟨good.lookup,insert good.sources (use _ (good.nearest found))⟩
  · cases h

theorem bind_at {t : Token} (source : introduces r t) : Achieves r bs (t :: bs) (Elaboration.bind t v i p) := by
  unfold Elaboration.bind
  apply sequence (track_ok t.toSite)
  intro _
  constructor
  intro q x z h good
  obtain ⟨_,_,read,h⟩ := (reads_bind ..).mp h
  cases read
  split at h
  · cases h
  · cases h
    exact declared ⟨t,v,i,p,false⟩ rfl rfl source good

theorem observation {t : Token} (source : introduces r t) : Achieves r bs (t :: bs) (bindObservation t) := by
  unfold bindObservation
  apply sequence (fresh_ok none)
  intro v
  constructor
  intro q x z h good
  obtain ⟨_,_,read,h⟩ := (reads_bind ..).mp h
  cases read
  split at h
  · cases h
  · cases h
    exact declared ⟨t,v,false,false,true⟩ rfl rfl source good

theorem awaited {t : Token} (use : refers r bs t) : Checks r bs (awaitObservation t) := by
  unfold awaitObservation
  constructor
  intro q x z h good
  obtain ⟨_,_,read,h⟩ := (reads_bind ..).mp h
  cases read
  split at h
  · rename_i l found
    repeat' first | cases h | split at h
    exact ⟨good.lookup,insert good.sources (use _ (good.nearest found))⟩
  · cases h

end ViveProofs.Inference.Origins
