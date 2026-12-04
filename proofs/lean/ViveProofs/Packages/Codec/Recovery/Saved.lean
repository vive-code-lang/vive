-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Recovery.Physical
import ViveProofs.Packages.Codec.Memo.Reader

namespace ViveProofs.Packages.Codec.Recovery
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Vive.Compiler.Package (packageMemo cacheEntry Previous InputKey)
open Vive.Compiler.Package.MemoFile (Entry Contents)
open Diagnostics.Cache (key restored)
open Cost.Cache (Saved selected)

def Stored (saved : Saved) := ∀ (n : String) (p : Previous), saved[n]? = some p → p.key = .stored p.key.encode

theorem stored (before : Memo.Frozen c) : Stored (.ofList c.previous.toList) := by
  intro n p hit
  have mem := Cost.Cache.picked _ hit
  rw [←before] at mem
  obtain ⟨x,_,eq⟩ := List.mem_map.mp mem
  cases eq
  rfl

private theorem cached_key {c : Admission.Bodies} (hit : selected saved c b) :
    ∃ old, saved[(key c b).decl.name]? = some old ∧ old.key.agrees (InputKey.logical (key c b)) := by
  obtain ⟨proc,ran⟩ := Option.isSome_iff_exists.mp hit
  unfold restored packageMemo at ran
  obtain ⟨old,lookup,ran⟩ := Option.bind_eq_some.mp ran
  obtain ⟨_,yes,_⟩ := Option.bind_eq_some.mp ran
  exact ⟨old,lookup,by unfold guard at yes; split at yes <;> first | assumption | contradiction⟩

theorem former {c : Admission.Bodies} (got : c.cached (packageMemo label saved f) sig (.ok b) = .ok r) (hit : r.reused) :
    ∃ old, saved[r.inputs.decl.name]? = some old ∧ old.key.agrees (InputKey.logical r.inputs) := by
  rw [Cost.Cache.issued] at got
  cases ok : Cost.Cache.refined c saved f b <;> rw [ok] at got
  · contradiction
  cases got
  exact cached_key hit

private theorem copied {r : Admission.Row} {saved : Saved} (known : saved[r.inputs.decl.name]? = some p) (was : r.reused) :
    (cacheEntry saved r).2.key = p.key := by
  unfold cacheEntry
  simp [was,Std.HashMap.getElem!_eq_get!_getElem?,known]

theorem encoded {c : Admission.Bodies} (old : Stored saved)
    (got : c.cached (packageMemo label saved f) sig (.ok b) = .ok r) :
    (cacheEntry saved r).2.key.encode = (InputKey.logical r.inputs).compress := by
  by_cases h : r.reused
  · obtain ⟨p,seen,ok⟩ := former got h
    rw [copied seen h]
    rw [old _ _ seen] at ok
    exact eq_of_beq ok
  · simp only [cacheEntry,if_neg h];rfl

theorem same_key {c : Admission.Bodies}
    (got : c.cached (packageMemo label saved f) sig (.ok b) = .ok r) (was : r.reused) :
    ∃ old, saved[r.inputs.decl.name]? = some old ∧ (cacheEntry saved r).2.key = old.key := by
  obtain ⟨p,seen,_⟩ := former got was
  exact ⟨p,seen,copied seen was⟩

end ViveProofs.Packages.Codec.Recovery
