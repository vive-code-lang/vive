-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Names
import ViveProofs.Packages.Memo.Headers
import ViveProofs.Packages.Publication

/-! Ordered call contracts of a package with cached local bodies
    followed by the prebuilt members from its dependencies. -/
namespace ViveProofs.Packages.Memo
open Vive.Core Admission

def localHeaders (rows : List Row) := rows.map (·.member.signature)

def headers (rows : List Row) (imports : Imports) := localHeaders rows ++ imports.members.map (·.signature)

def Aligned (imports : Imports) := ∀ m ∈ imports.members, m.checked.decl.name = m.signature.name

def contracts (records : List Record) (rows : List Row) (inputs : Imports) :=
  (localHeaders rows).map (declaredContract records) ++ inputs.members.map (fun m => contract m.checked.decl)

structure Ordered (records : List Record) (inputs : Imports) (rows : List Row) (checked : Checked) : Prop where
  unique : ((headers rows inputs).map Proc.name).Nodup
  members : ∀ row ∈ rows, Describes records row.member
  sequence : checked.procs.map (fun q => contract q.decl) = contracts records rows inputs

theorem Issued.prepared (good : Issued memo) (run : prepareBindings p mode supplied (some memo) excluded = .ok unit) :
    unit.sources = headers unit.rows supplied ∧ Ordered p.records supplied unit.rows unit.checked := by
  obtain ⟨b,r,prepared⟩ := Result.bind_ok run
  obtain ⟨⟨ps,rs⟩,chk,out⟩ := Result.bind_ok prepared
  obtain ⟨recs,source,_⟩ := bound_records r
  obtain ⟨local_,checked,rows⟩ := good.rows b.source b.locals chk
  rw [recs] at rows
  have names_ : b.source.procs = headers rs supplied := by rw [source,←local_]; rfl
  have uniq := bound_unique r
  rw [names_] at uniq
  cases Except.ok.inj out
  refine ⟨names_,uniq,rows,?_⟩
  dsimp only
  rw [final_contracts,←checked]
  simp only [contracts,localHeaders,List.map_append,List.map_map]
  exact congrArg (· ++ _) (List.map_congr_left rows)

theorem Issued.checked (ok : Issued memo) (run : checkPackage p supplied memo Publication.Snapshot.mk = .ok s) :
    Ordered p.records supplied s.rows s.checked := by
  obtain ⟨unit,rows,h,rfl⟩ := prepared_output run
  exact (ok.prepared h).2

private theorem name (d : Proc) : (declaredContract records d).name = d.name := by
  unfold declaredContract
  split <;> rfl

variable {inputs : Imports} {checked : Checked}

theorem Ordered.names (ok : Ordered records inputs rows checked) (a : Aligned inputs) :
    checked.procs.map (·.decl.name) = (headers rows inputs).map Proc.name := by
  have eq := congrArg (List.map Proc.name) ok.sequence
  have deps : inputs.members.map (·.checked.decl.name) = inputs.members.map (·.signature.name) := List.map_congr_left a
  simpa [contracts,headers,List.map_map,Function.comp_def,contract,name,deps] using eq

theorem Ordered.distinct (ok : Ordered records inputs rows checked) (a : Aligned inputs) :
    (checked.procs.map (·.decl.name)).Nodup := (ok.names a).symm ▸ ok.unique

theorem Ordered.declaration (ok : Ordered records inputs rows checked) (a : Aligned inputs) (m : r ∈ rows) :
    ∃ q, checked.findProc? r.member.signature.name = some q ∧
      contract q.decl = declaredContract records r.member.signature := by
  have used : declaredContract records r.member.signature ∈ checked.procs.map (fun q => contract q.decl) := by
    rw [ok.sequence]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,rfl⟩)
  obtain ⟨q,mem,same⟩ := List.mem_map.mp used
  have names : q.decl.name = r.member.signature.name := (congrArg Proc.name same).trans (name _)
  rw [←names]
  exact ⟨q,findDecl?_named (ok.distinct a) mem,same⟩

end ViveProofs.Packages.Memo
