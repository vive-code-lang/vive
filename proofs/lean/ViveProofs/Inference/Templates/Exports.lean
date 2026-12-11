-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Purity.Public
import Vive.Surface.Elaboration

/-! The companion public table contains one source declaration per
    exported scheme and its lexical procedure references. It includes
    schemes with no closed requests. -/

namespace ViveProofs.Inference.Templates

open Vive.Surface Vive.Surface.Elaboration

open Elaboration.Templates (exportOne exported)
open ViveProofs.Surface.Rewrite (Paired bind_ok pure_ok mapM_spec possible_mapM)
open Lexical (References calls_iff)

def Selected (ts : Table) (pub : Visible) : Array (String × NumericTemplate) :=
  (ts.toList.filter fun p => pub.contains p.1).toArray

def Represents (env : TypeEnv) (ts : Table) (t : NumericTemplate) (s : NumericScheme) :=
  s.path = t.path ∧ s.decl = t.decl ∧ References env ts.contains t s.calls

def Exports (env : TypeEnv) (ts : Table) (pub : Visible) (rows : Array NumericScheme) :=
  Paired (fun p s => Represents env ts p.2 s) (Selected ts pub) rows

theorem selected_iff (ts : Table) (pub : Visible) (n : String) (t : NumericTemplate) :
    (n,t) ∈ Selected ts pub ↔ ts[n]? = some t ∧ n ∈ pub := by
  simp [Selected,Std.HashMap.mem_toList_iff_getElem?_eq_some,← Std.HashSet.mem_iff_contains]

theorem record_iff (env : TypeEnv) (ts : Table) (t : NumericTemplate) (s : NumericScheme) :
    exportOne env ts t = .ok s ↔ Represents env ts t s := by
  cases s
  unfold exportOne Represents
  rw [bind_ok]
  simp only [pure_ok,calls_iff,NumericScheme.mk.injEq]
  simp [eq_comm,and_comm,and_left_comm,and_assoc]

private theorem selected_map (env : TypeEnv) (ts : Table) (pub : Visible) :
    exported env ts pub = (Selected ts pub).mapM (fun p => exportOne env ts p.2) := by
  unfold exported Selected
  rw [Std.HashMap.foldM_eq_foldlM_toList,Array.mapM_eq_foldlM,List.foldlM_toArray,List.foldlM_filter]

theorem exported_iff (env : TypeEnv) (ts : Table) (pub : Visible) (rows : Array NumericScheme) :
    exported env ts pub = .ok rows ↔ Exports env ts pub rows := by
  rw [selected_map]
  exact mapM_spec (fun p _ s => record_iff env ts p.2 s) rows

theorem has_exports (ok : Elaboration.Templates.collect units original pub = .ok ts) (env : TypeEnv) :
    ∃ rows, exported env ts pub = .ok rows := by
  rw [selected_map]
  apply possible_mapM
  rintro ⟨n,t⟩ mem
  obtain ⟨refs,h⟩ := Purity.collected_body ok env ((selected_iff ..).mp mem).1
  exact ⟨⟨t.path,t.decl,refs⟩,(record_iff ..).mpr ⟨rfl,rfl,h⟩⟩

theorem Exports.contains (h : Exports env ts pub rows) (s : NumericScheme) :
    s ∈ rows ↔ ∃ n : String, ∃ t, ts[n]? = some t ∧ n ∈ pub ∧ Represents env ts t s := by
  constructor
  · intro mem
    obtain ⟨⟨n,t⟩,entry,rep⟩ := Paired.mem_right h mem
    obtain ⟨hit,vis⟩ := (selected_iff ..).mp entry
    exact ⟨n,t,hit,vis,rep⟩
  · rintro ⟨n,t,hit,vis,rep⟩
    obtain ⟨x,mem,read⟩ := Paired.mem_left h ((selected_iff ..).mpr ⟨hit,vis⟩)
    have eq := ((record_iff ..).mpr read).symm.trans ((record_iff ..).mpr rep)
    exact Except.ok.inj eq ▸ mem

theorem stored_key {k : String} (eq : (schemes initial units)[k]? = some t) : t.decl.name.text = k := by
  obtain ⟨u,_,d,_,name,val⟩ := source_of_scheme eq
  obtain ⟨⟨f,b⟩,_,rfl⟩ := Option.map_eq_some.mp val
  exact name

theorem Exports.name_iff (h : Exports env (schemes initial units) pub rows) (k : String) :
    (∃ s ∈ rows, s.decl.name.text = k) ↔ k ∈ pub ∧ Declared units k := by
  rw [← declared_iff initial]
  constructor
  · rintro ⟨s,mem,rfl⟩
    obtain ⟨n,t,hit,vis,_,eq,_⟩ := (h.contains _).mp mem
    rw [eq,stored_key hit]
    have yes : (schemes initial units)[n]?.isSome := by simp [hit]
    exact ⟨vis,by simpa using yes⟩
  · rintro ⟨vis,mem⟩
    have yes : (schemes initial units)[k]?.isSome := by simpa using mem
    obtain ⟨t,hit⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨s,mem,_,decl,_⟩ := Paired.mem_left h ((selected_iff ..).mpr ⟨hit,vis⟩)
    exact ⟨s,mem,by rw [decl,stored_key hit]⟩

theorem Exports.names (h : Exports env (schemes initial units) pub rows) :
    rows.map (·.decl.name.text) = (Selected (schemes initial units) pub).map (·.1) := by
  have size := h.1
  apply Array.ext
  · simp [size]
  · intro i a b
    simp only [Array.size_map] at a b
    let p := (Selected (schemes initial units) pub)[i]
    have rep : Represents env (schemes initial units) p.2 rows[i] := h.2 i b a
    have sel := (selected_iff (schemes initial units) pub p.1 p.2).mp (Array.getElem_mem b)
    simp only [Array.getElem_map,rep.2.1,stored_key sel.1]
    rfl

theorem Exports.unique (h : Exports env (schemes initial units) pub rows) :
    (rows.toList.map (·.decl.name.text)).Nodup := by
  rw [← Array.toList_map,h.names]
  have unique_ := Std.HashMap.distinct_keys_toList (m := schemes initial units)
  have sel := unique_.filter (fun p => pub.contains p.1)
  simpa [Selected,List.Nodup,List.pairwise_map] using sel

theorem checkPrepared_exports (ok : checkPrepared units env ext pub = .ok out) :
    Exports out.types (schemes env units) pub out.numericSchemes := by
  unfold checkPrepared at ok
  obtain ⟨ts,plans,ok⟩ := bind_ok.mp ok
  cases (collect_headers plans).2
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨⟨⟨_,_⟩,_⟩,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,table,ok⟩ := bind_ok.mp ok
  cases Except.ok.inj ok
  exact (exported_iff ..).mp table

theorem checkPrepared_scheme_name (ok : checkPrepared units env ext pub = .ok out) (k : String) :
    (∃ s ∈ out.numericSchemes, s.decl.name.text = k) ↔ k ∈ pub ∧ Declared units k :=
  (checkPrepared_exports ok).name_iff k

end ViveProofs.Inference.Templates
