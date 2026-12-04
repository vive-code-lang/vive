-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Producer.Batch
import ViveProofs.Codes.Lookup.Kernel
import Vive.Compiler.Correspondence.Tables.Reader

/-! Link a column to the table actually called by a selected
    worker. The catalog supplies the retained lexical declaration
    and a certificate for its selected lookup instruction. -/
namespace ViveProofs.Codes.Lookup.Producer
open Vive.Surface.Frame.CodeLookup
open Vive.Surface.Frame.CodeLookup.Packing (Item Entry)
namespace Render
open Vive.Compiler.Correspondence
open Vive.Core (CheckedProc Result)
open Vive.Core.TableScans (Lookup)
open CoreSyntax.Header (Name)

instance : Decidable (Source c d) := by
  have one : (∃ row, d.body = #[row] ∧ row.words = Vive.Source.tokens (text c.ns)) ↔
      d.body.toList.map Vive.Source.Line.words = [Vive.Source.tokens (text c.ns)] := by
    rw [List.map_eq_cons_iff]
    constructor
    · rintro ⟨r,h,eq⟩
      exact ⟨r,[],by simp [h],eq,rfl⟩
    · rintro ⟨r,rs,rows,eq,e⟩
      have done_ : rs = [] := List.map_eq_nil_iff.mp e
      rw [done_] at rows
      exact ⟨r,Array.toList_inj.mp rows,eq⟩
  unfold Source
  rw [one]
  infer_instance

def Site (d : Vive.Source.Declaration) (path : String) (line : Nat) :=
  ∀ row ∈ d.header::d.body.toList, row.file = some path ∧ row.number = line

instance : Decidable (Site d path n) := by unfold Site; infer_instance

structure Installed (pool : Tables.Pool) (names : Selection.Names) (t : Table graph) (c : Column) (path : String) (line : Nat) where
  entry : Tables.Entry pool graph names t.name
  source : Source c entry.source.raw
  site : Site entry.source.raw path line

def installed (pool : Tables.Pool) (names : Selection.Names) (t : Table graph) (c : Column) (path : String) (line : Nat) :
    Result (Installed pool names t c path line) := do
  let e ← Tables.certify pool graph names t.name
  if h : Source c e.source.raw ∧ Site e.source.raw path line then
    return ⟨e,h.1,h.2⟩
  throw s!"lookup column '{c.name}' differs from its retained declaration at {path}:{line}"

private theorem found (t : Table graph) : graph.findProc? t.name = some t.proc := by
  have h := t.found
  unfold Vive.Core.Reference.Machine.findProc at h
  split at h <;> simp_all

private theorem unique {p q : CheckedProc} (eq : p = q) (a : Lookup p) (b : Lookup q) : a.table = b.table := by
  subst q
  have h := Option.some.inj (a.load.symm.trans b.load)
  injection h with h
  injection h

theorem Installed.table {names : Selection.Names} (h : Installed pool names t c path line) (ok : Sound c) : t.cert.table = c.table := by
  have same := Option.some.inj ((found t).symm.trans h.entry.found)
  have payload := h.entry.checked
  exact (unique same t.cert.toLookup payload.lookup).trans (Except.ok.inj (payload.table.symm.trans (ok.image h.source)))

def target (l : Layout graph) : Field → Table graph
  | .names => l.names | .offsets => l.offsets | .tags => l.tags | .buckets => l.buckets

theorem project (l : Layout graph) (f : Field) : (target l f).words = f.read l.image := by cases f <;> rfl

structure Catalogued (pool : Tables.Pool) (names : Selection.Names) (l : Layout graph) (group : String)
    (xs : Array Item) (path : String) (line : Nat) where
  longest : l.longest = (Packing.generate xs).longest.toUInt64
  mask : l.mask = (Producer.mask xs).toUInt64
  columns : ∀ f : Field, Installed pool names (target l f) (column group f xs) path line

def catalogue (pool : Tables.Pool) (names : Selection.Names) (l : Layout graph) (group : String)
    (xs : Array Item) (path : String) (line : Nat) : Result (Catalogued pool names l group xs path line) := do
  let data := Packing.generate xs
  if h : l.longest = data.longest.toUInt64 ∧ l.mask = (Producer.mask xs).toUInt64 then
    let get (f : Field) := installed pool names (target l f) (ofImage group f data) path line
    let ns ← get .names
    let os ← get .offsets
    let ts ← get .tags
    let bs ← get .buckets
    return ⟨h.1,h.2,fun f => match f with | .names => ns | .offsets => os | .tags => ts | .buckets => bs⟩
  throw s!"lookup size constants differ at {path}:{line}"

private theorem image_ext {a b : Image} (longest : a.longest = b.longest) (mask : a.mask = b.mask)
    (data : ∀ f : Field, f.read a = f.read b) : a = b := by
  have n := data .names
  have o := data .offsets
  have t := data .tags
  have c := data .buckets
  cases a; cases b; simp_all [Field.read]

theorem Catalogued.image {names : Selection.Names} (h : Catalogued pool names l group xs path line) (name : Name group) (filled : 0 < xs.size)
    (valid : Admissible xs) (limits : Limits xs) : l.image = generated xs := by
  refine image_ext h.longest h.mask ?_
  intro f
  have table := (h.columns f).table (sound name valid filled limits f)
  rw [←project l f,Table.words,table,table_words]

end Render

end ViveProofs.Codes.Lookup.Producer
