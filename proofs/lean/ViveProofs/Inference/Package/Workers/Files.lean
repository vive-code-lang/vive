-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Workers.FileStep

/-! The compiled map at a local path is exactly the concatenation
    of all groups routed there, in input order, with each group's
    adapters following its primary declarations. Every nonempty
    group reaches its local destination. -/

namespace ViveProofs.Inference.Package.Workers

open Vive.Surface Vive.Surface.Elaboration

open Vive.Surface.Package (Inputs InputFile CompiledFiles SourcePaths annotate)
open Vive.Core.Result (bind_ok)
open Vive.Source (Declaration)

namespace Files

def ordered (files : Array InputFile) (names : Labels) (sealed : Sealed) (ws : Tables) (rows : List Row) (path : String) :=
  rows.flatMap fun row => sent files names sealed ws row path

private theorem collect {rows : List Row}
    (ok : rows.foldlM (CompiledFiles.place (SourcePaths.ofFiles files) ws labels sealed) initial = .ok out) (h : Lookup initial groups) :
    (∀ r ∈ rows, Ready files ws r) ∧ Lookup out (fun path => groups path ++ ordered files labels sealed ws rows path) := by
  induction rows generalizing initial groups with
  | nil => cases ok; exact ⟨by simp,by simpa [ordered] using h⟩
  | cons row rows ih =>
    obtain ⟨_,put,more⟩ := bind_ok ok
    obtain ⟨ready,records⟩ := ih more (update put h)
    exact ⟨List.forall_mem_cons.mpr ⟨step_ready put,ready⟩,by simpa [ordered,List.append_assoc] using records⟩

structure Installed (files : Array InputFile) (ws : Tables) (labels : Labels) (sealed : Sealed) (rows : Array Row)
    (out : CompiledFiles) : Prop where
  ready : ∀ r ∈ rows, Ready files ws r
  lookup : Lookup out (ordered files labels sealed ws rows.toList)

theorem installed (ok : CompiledFiles.collect (SourcePaths.ofFiles fs) ws names sealed signatures rows = .ok out) :
    Installed fs ws names sealed rows out := by
  rw [CompiledFiles.collect,←Array.foldlM_toList] at ok
  obtain ⟨ready,lookup⟩ := collect ok (groups := fun _ => []) (by simp [Lookup,pack])
  exact ⟨by simpa using ready,lookup⟩

def Stored (modules : Std.HashMap String Vive.Source.Module) (disk : String) (d : Declaration) :=
  ∃ m, modules[disk]? = some m ∧ d ∈ m.declarations

def Forwarded (files : Array InputFile) (ws : Tables) (names : Labels) (sealed : Sealed) (row : Row)
    (disk : String) (d : Declaration) :=
  Destination files row.1 disk ∧ ∃ q, (q ∈ row.2 ∨ q ∈ ws.getD row.1 #[]) ∧ annotate names sealed q = d

private theorem sent_iff : d ∈ sent files names sealed ws row disk ↔ Forwarded files ws names sealed row disk d := by
  unfold sent Forwarded
  rw [←destination_iff]
  split <;> simp_all [records,contents,or_and_right,exists_or]

private theorem contains {xs : List Declaration} :
    (∃ m, pack path xs = some m ∧ d ∈ m.declarations) ↔ d ∈ xs := by cases xs <;> simp [pack,bundle]

theorem Installed.stored (h : Installed files ws names sealed rows out) :
    Stored out.compiled path d ↔ ∃ row ∈ rows, Forwarded files ws names sealed row path d := by
  unfold Stored
  rw [h.lookup path,contains]
  simp [ordered,sent_iff]

theorem Installed.accepted (h : Installed files ws names sealed rows out) (hit : row ∈ rows) (member : d ∈ row.2 ∨ d ∈ ws.getD row.1 #[]) :
    ∃ path, Destination files row.1 path ∧ Stored out.compiled path (annotate names sealed d) := by
  obtain ⟨path,selected⟩ := h.ready row hit (Array.ne_empty_of_mem (Array.mem_append.mpr member))
  have target := (destination_iff ..).mp selected
  exact ⟨path,target,h.stored.mpr ⟨row,hit,target,d,member,rfl⟩⟩

theorem Installed.local_module {disk : String} (h : Installed files ws names sealed rows out)
    (hit : out.compiled[disk]? = some u) :
    Local files disk ∧ u.file = some disk ∧ u.declarations ≠ #[] ∧ u.dependencies = [] := by
  rw [h.lookup disk,pack] at hit
  split at hit <;> try contradiction
  rename_i full
  have present := List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr full)
  obtain ⟨d,seen⟩ := List.exists_mem_of_ne_nil _ present
  obtain ⟨row,_,mem⟩ := List.mem_flatMap.mp seen
  cases Option.some.inj hit
  exact ⟨(sent_iff.mp mem).1.here,rfl,by simpa [bundle] using present,rfl⟩

end Files

end ViveProofs.Inference.Package.Workers
