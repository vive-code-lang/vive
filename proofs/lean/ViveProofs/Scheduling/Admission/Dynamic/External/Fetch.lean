-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Poll

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical (HostFrame)

def fetch (ask : σ → Result (Option Effect × σ)) : Nat → σ → Option (Effect × σ)
  | 0,_ => none
  | n+1,s =>
    match ask s with
    | .ok (some r,t) => some (r,t)
    | .ok (none,t) => fetch ask n t
    | .error _ => none

theorem fetched (h : fetch f fuel state = some (r,z)) : Settles f state r z := by
  induction fuel generalizing state with
  | zero => cases h
  | succ n ih =>
    unfold fetch at h
    split at h
    · cases h; exact .reply (by assumption)
    · exact .wait (by assumption) (ih h)
    · cases h

theorem Settles.enough (h : Settles f state r z) : ∃ n, ∀ k ≥ n, fetch f k state = some (r,z) := by
  induction h with
  | reply hit =>
    refine ⟨1,?_⟩
    rintro (_|k) size
    · omega
    simp [fetch,hit]
  | wait hold _ ih =>
    obtain ⟨n,found⟩ := ih
    refine ⟨n+1,?_⟩
    rintro (_|k) size
    · omega
    rw [fetch,hold]
    exact found k (by omega)

def bounded (poll : Poller σ) (fuel : Nat) : HostFrame.ProviderFn σ :=
  fun name args mem state => fetch (poll (.external name) args mem) fuel state

theorem response {f : HostFrame} (hit : f.response (HostFrame.oracle (bounded poll n)) args x v z) :
    f.response (settled poll) args x v z := by
  obtain ⟨sz,r,offer,rest⟩ := hit
  exact ⟨sz,r,fetched offer,rest⟩

theorem ample {f : HostFrame} (hit : f.response (settled poll) args x v z) :
    ∃ n, ∀ k ≥ n, f.response (HostFrame.oracle (bounded poll k)) args x v z := by
  obtain ⟨sz,r,answer_,rest⟩ := hit
  obtain ⟨n,enough⟩ := Settles.enough answer_
  exact ⟨n,fun k le => ⟨sz,r,enough k le,rest⟩⟩

end ViveProofs.Scheduling.Admission.Dynamic.External
