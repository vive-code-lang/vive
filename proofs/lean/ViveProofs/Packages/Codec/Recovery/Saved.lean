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

def Stored (saved : Saved) := ∀ (n : String) (p : Previous), saved.frames[n]? = some p → p.key = .stored p.key.encode

theorem stored (before : Memo.Frozen c) : Stored (Cost.Cache.savedRows c.previous.toList terms records) := by
  intro n p hit
  have mem := Cost.Cache.picked _ hit
  rw [←before] at mem
  obtain ⟨x,_,eq⟩ := List.mem_map.mp mem
  cases eq
  rfl

private theorem cached_key {c : Admission.Bodies} (hit : selected saved c b) :
    ∃ old, saved.frames[(key c b).decl.name]? = some old ∧
      saved.matches old.key (key c b).records ∧ old.key.agrees (key c b) := by
  obtain ⟨proc,ran⟩ := Option.isSome_iff_exists.mp hit
  unfold restored packageMemo at ran
  obtain ⟨old,lookup,ran⟩ := Option.bind_eq_some.mp ran
  obtain ⟨_,yes,_⟩ := Option.bind_eq_some.mp ran
  unfold guard at yes
  split at yes
  · rename_i both
    exact ⟨old,lookup,Bool.and_eq_true_iff.mp both⟩
  · contradiction

theorem former {c : Admission.Bodies} (got : c.cached (packageMemo label saved) sig (.ok b) = .ok r) (hit : r.reused) :
    ∃ old, saved.frames[r.inputs.decl.name]? = some old ∧
      saved.matches old.key r.inputs.records ∧ old.key.agrees r.inputs := by
  rw [Cost.Cache.issued] at got
  cases ok : Diagnostics.Cache.obtainProc c (packageMemo label saved) b <;> rw [ok] at got
  · contradiction
  cases got
  exact cached_key hit

/-- A fresh frame compares the actual normalized terms. This also
    preserves the key sent to a disk reader, including the record names. -/
theorem fresh_key (before current : Admission.Inputs) (saved : Saved)
    (records : saved.matches (.fresh before) current.records)
    (agrees : (InputKey.fresh before).agrees current) :
    InputKey.logical before = InputKey.logical current := by
  have same : before.records.map InputKey.record = current.records.map InputKey.record :=
    of_decide_eq_true records
  have names : before.records.map Record.name = current.records.map Record.name := by
    simpa only [List.map_map, Function.comp_def, InputKey.record] using
      congrArg (List.map Record.name) same
  have terms : InputKey.normalized before = InputKey.normalized current := of_decide_eq_true agrees
  simp only [InputKey.logical, terms, names]

/-- Every name admitted through a disk snapshot came from the current
    catalog and its entire normalized declaration appeared in the old one. -/
theorem referenced {snap : Vive.Compiler.Package.MemoSnapshot} (yes : (snap.openRows records).matches (.stored bytes) reached)
    (needed : r ∈ reached) :
    ∃ src ∈ records, src.name = r.name ∧
      (r.name,(toJson (InputKey.record src)).compress) ∈ snap.records.getD [] := by
  unfold Vive.Compiler.Package.Saved.matches at yes
  have found := List.all_eq_true.mp yes r needed
  unfold Vive.Compiler.Package.MemoSnapshot.openRows at found
  cases data : snap.records with
  | none => simp [data] at found
  | some terms =>
    simp only [data,Option.elim_some] at found
    have unpack (x : Option (Thunk (String × Bool))) (ok : x.any (·.get.2)) :
        ∃ t, x = some t ∧ t.get.2 = true := by cases x <;> simp_all
    obtain ⟨entry,hit,checked⟩ := unpack _ found
    obtain ⟨src,member,eq⟩ := List.mem_map.mp (Cost.Cache.picked _ hit)
    obtain ⟨name,body⟩ := Prod.mk.inj eq
    subst entry
    change ((Std.HashMap.ofList terms)[src.name]? == some (toJson (InputKey.record src)).compress) = true at checked
    refine ⟨src,member,name,?_⟩
    rw [←name]
    exact Cost.Cache.picked terms (eq_of_beq checked)

private theorem copied {r : Admission.Row} {saved : Saved} (known : saved.frames[r.inputs.decl.name]? = some p) (was : r.reused) :
    (cacheEntry saved r).2.key = p.key := by
  unfold cacheEntry
  simp [was,Std.HashMap.getElem!_eq_get!_getElem?,known]

theorem encoded {c : Admission.Bodies} (old : Stored saved)
    (got : c.cached (packageMemo label saved) sig (.ok b) = .ok r) :
    (cacheEntry saved r).2.key.encode = (InputKey.logical r.inputs).compress := by
  by_cases h : r.reused
  · obtain ⟨p,seen,_,ok⟩ := former got h
    rw [copied seen h]
    rw [old _ _ seen] at ok
    exact eq_of_beq ok
  · simp only [cacheEntry,if_neg h];rfl

theorem same_key {c : Admission.Bodies}
    (got : c.cached (packageMemo label saved) sig (.ok b) = .ok r) (was : r.reused) :
    ∃ old, saved.frames[r.inputs.decl.name]? = some old ∧ (cacheEntry saved r).2.key = old.key := by
  obtain ⟨p,seen,_⟩ := former got was
  exact ⟨p,seen,copied seen was⟩

end ViveProofs.Packages.Codec.Recovery
