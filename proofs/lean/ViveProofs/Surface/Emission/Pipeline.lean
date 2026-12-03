-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Emission.Primary

/-! Body collection, sharing, and insertion of nominal definitions
    preserve every statement procedure. The returned file groups
    follow the original source units in order. -/

namespace ViveProofs.Surface.Emission

open Vive.Surface

open Vive.Source (Declaration)
open Vive.Core.Result (bind_ok)

def Included (p : Pipeline) (layouts : Layouts) (files : Store) (f : CheckedFunction) :=
  ∃ l d, Primary p layouts f l d ∧ Stored files f.path d

theorem Included.later (h : Included p ls before f) (keep : Keeps before after) : Included p ls after f :=
  let ⟨l,d,primary,mem⟩ := h
  ⟨l,d,primary,keep _ _ mem⟩

private theorem bodies {fs : List CheckedFunction} (run : fs.foldlM (Pipeline.collectBody p ls) s = .ok z) :
    Keeps s.2 z.2 ∧ ∀ f ∈ fs, StatementBody f → Included p ls z.2 f := by
  induction fs generalizing s with
  | nil => cases run; exact ⟨.refl _,by simp⟩
  | cons f fs ih =>
    obtain ⟨_,first,more⟩ := bind_ok run
    obtain ⟨keep,rest⟩ := ih more
    refine ⟨(collect_keeps first).then keep,List.forall_mem_cons.mpr ⟨fun h => ?_,rest⟩⟩
    exact Included.later (collect_primary first h) keep

abbrev Row := String × Array Declaration

private def add (old : Store) (row : Row) := old.insert row.1 (row.2 ++ old.getD row.1 #[])
private def prepended (old extra : Store) := extra.fold (fun m k ds => add m (k,ds)) old

private theorem pushed (store : Store) (row : Row) : Keeps store (add store row) := by
  intro k d mem
  by_cases h : row.1 = k <;>
    simp [Stored,add,h,Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.getElem?_insert] at *
  · exact .inr mem
  · exact mem

private theorem kept (old : Store) (xs : List Row) : Keeps old (xs.foldl add old) := by
  induction xs generalizing old with
  | nil => exact .refl _
  | cons x _ ih => exact (pushed old x).then (ih (add old x))

private theorem nominal (old extra : Store) : Keeps old (prepended old extra) := by
  rw [prepended,Std.HashMap.fold_eq_foldl_toList]
  exact kept old extra.toList

def Every (p : Pipeline) (ls : Layouts) (out : Store) := ∀ f ∈ p.checked.functions, StatementBody f → Included p ls out f

def Output (p : Pipeline) (files : Store) := p.units.map fun (path,_) => (path,files.getD path #[])

theorem compiled (ok : Pipeline.lowerUnits p ls = .ok rows) : ∃ files, Every p ls files ∧ rows = Output p files := by
  unfold Pipeline.lowerUnits at ok
  obtain ⟨⟨known_,fs⟩,build,done_⟩ := bind_ok ok
  rw [←Array.foldlM_toList] at build
  exact ⟨prepended fs p.nominalUnits,
    fun f mem h => ((bodies build).2 f (Array.mem_toList.mpr mem) h).later (nominal fs p.nominalUnits),(Except.ok.inj done_).symm⟩

theorem paths (ok : Pipeline.lowerUnits p ls = .ok rows) : rows.map Prod.fst = p.units.map Prod.fst := by
  obtain ⟨_,_,rfl⟩ := compiled ok
  rw [Output,Array.map_map]
  rfl

def Home (units : Array (String × ParsedModule)) (path : String) := ∃ u, (path,u) ∈ units

def Found (rows : Array Row) (path : String) (d : Declaration) := ∃ ds, (path,ds) ∈ rows ∧ d ∈ ds

theorem primary (ok : Pipeline.lowerUnits p ls = .ok rows) (seen : f ∈ p.checked.functions) (code : StatementBody f)
    (home : Home p.units f.path) : ∃ l d, Primary p ls f l d ∧ Found rows f.path d := by
  obtain ⟨u,hit⟩ := home
  obtain ⟨files,all,rfl⟩ := compiled ok
  obtain ⟨l,d,body,mem⟩ := all f seen code
  exact ⟨l,d,body,_,Array.mem_map.mpr ⟨(f.path,u),hit,rfl⟩,mem⟩

end ViveProofs.Surface.Emission
