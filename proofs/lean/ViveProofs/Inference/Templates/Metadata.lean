-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Registry

/-! The provenance of an instance is its authored plan and the
    ordered list of requesting sites with that exact nominal key.
    A second request appends its site to the existing instance. -/

namespace ViveProofs.Inference.Templates

open Vive.Surface Vive.Surface.Elaboration

structure Occurrence where
  request : TemplateCall
  argument : Ty
  worker : String

def Occurrence.key (c : Occurrence) := Templates.key c.request c.argument

def issued (s : Instances) (req : TemplateCall) (a : Ty) : Occurrence :=
  let k := key req a
  ⟨req, a, s.names[k]?.getD (freshName s k)⟩

def location (req : TemplateCall) : TemplateRequestOrigin := ⟨req.functionName,req.path,req.site⟩

def locations (xs : List Occurrence) (k : Key) : List TemplateRequestOrigin :=
  xs.filterMap fun c => if c.key = k then some (location c.request) else none

def metadata (ts : Table) (xs : List Occurrence) (k : Key) : TemplateOrigin :=
  let t := template ts k
  {source := t.decl, binder := t.binder.text, argument := k.2, requests := (locations xs k).toArray}

private theorem append_one (xs : List α) (x : α) : (xs ++ [x]).toArray = xs.toArray.push x := by
  rw [← Array.toList_inj]
  simp

theorem metadata_updated (ts xs) (c : Occurrence) :
    metadata ts (xs ++ [c]) c.key =
      {metadata ts xs c.key with requests := (metadata ts xs c.key).requests.push (location c.request)} := by
  have eq : locations (xs ++ [c]) c.key = locations xs c.key ++ [location c.request] := by simp [locations]
  simp only [metadata, eq, append_one]

theorem metadata_retained (ts xs) (c : Occurrence) (ne : c.key ≠ k) :
    metadata ts (xs ++ [c]) k = metadata ts xs k := by simp [metadata, locations, ne]

structure Tracks (ts : Table) (log : List Occurrence) (s : Instances) : Prop where
  named : ∀ c ∈ log, s.names[c.key]? = some c.worker
  origin : ∀ (k : Key) n, s.names[k]? = some n → s.origins[n]? = some (metadata ts log k)
  only : ∀ (n : String) o, s.origins[n]? = some o → ∃ k : Key, s.names[k]? = some n

theorem Tracks.empty (ts rows) : Tracks ts [] {rows} := ⟨by simp, by simp, by simp⟩

private theorem Tracks.absent {k : Key} (h : Tracks ts xs s) (miss : s.names[k]? = none) : locations xs k = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro c mem
  have ne : c.key ≠ k := by
    intro eq
    have name := h.named c mem
    rw [eq, miss] at name
    cases name
  simp [ne]

private theorem Tracks.created {k : Key} (h : Tracks ts xs s) (num : Numbered s.names)
    (miss : s.names[k]? = none) (lookup : ts[k.1]? = some t) (row : Inferred) :
    Tracks ts xs (created s k t row) := by
  let name := freshName s k
  have fresh : Fresh s.names name := num.fresh k.1
  have desc : template ts k = t := get_of_hit lookup
  constructor
  · exact fun c mem => kept miss (h.named c mem) _
  · intro j n hit
    simp only [Templates.created, Std.HashMap.getElem?_insert, beq_iff_eq] at hit
    split at hit
    · subst j
      cases hit
      simp [Templates.created, metadata, h.absent miss, desc]
    · have ne : freshName s k ≠ n := fun eq => fresh _ (eq.symm ▸ hit)
      simp [Templates.created, Std.HashMap.getElem?_insert, ne, h.origin _ _ hit]
  intro n o hit
  simp only [Templates.created, Std.HashMap.getElem?_insert, beq_iff_eq] at hit
  split at hit
  · subst n
    exact ⟨k, Std.HashMap.getElem?_insert_self⟩
  · obtain ⟨j, val⟩ := h.only _ _ hit
    exact ⟨j, kept miss val _⟩

theorem Tracks.record (h : Tracks ts xs s) (num : Numbered s.names) (c : Occurrence)
    (hit : s.names[c.key]? = some c.worker) : Tracks ts (xs ++ [c]) (s.record c.request c.worker) := by
  constructor
  · intro x mem
    rcases List.mem_append.mp mem with m | last
    · exact h.named _ m
    cases List.mem_singleton.mp last
    exact hit
  · intro k n val
    change s.names[k]? = some n at val
    by_cases same : c.key = k
    · subst k
      cases Option.some.inj (val.symm.trans hit)
      have previous := get_of_hit (h.origin _ _ hit)
      simp only [Instances.record, metadata_updated, previous, location, Std.HashMap.getElem?_insert_self]
    · have ne : c.worker ≠ n := fun eq => same (num.unique _ _ _ (eq ▸ hit) val)
      simp [Instances.record, Std.HashMap.getElem?_insert, ne, h.origin _ _ val, metadata_retained ts xs c same]
  intro n o found
  simp only [Instances.record, Std.HashMap.getElem?_insert, beq_iff_eq] at found
  split at found
  · subst n
    exact ⟨_, hit⟩
  · exact h.only _ _ found

theorem Issued.tracks (step : Issued ts r a s q next z) (h : Tracks ts log s) (num : Numbered s.names) :
    Tracks ts (log ++ [issued s r a]) next := by
  cases step with
  | reused hit _ =>
    simp only [issued, hit, Option.getD_some]
    exact h.record num _ hit
  | made miss t val row _ _ _ _ _ =>
    simp only [issued, miss, Option.getD_none]
    have h' := h.created num miss val row
    exact h'.record (num.insert miss) _ Std.HashMap.getElem?_insert_self

end ViveProofs.Inference.Templates
