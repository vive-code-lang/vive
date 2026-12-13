-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Tables.Procedure
import ViveProofs.CoreSyntax.Linked.Program
import ViveProofs.CoreSyntax.Header.Symbols

/-! Literal tables are ordinary workers in the linked inventory.
    Visibility and the original declaration body travel with the
    pending table through classification. -/
namespace ViveProofs.CoreSyntax.Physical.Tables
open Vive.Core (WordWidth Line tableWidth WordTable)
open Vive.Core.Syntax (RawProc)
open Vive.Source (Declaration)
open Vive.Frontend (locatedLine Inputs)
open Vive.Frontend.Inputs (worker)
open Header (Symbol ColumnKey declaration_iff bind_iff)

def raw (ln : Line) (hidden : Bool) (n : String) (w : WordWidth) : RawProc :=
  {header := ln,name := n,sig := [],isPrivate := hidden,tableWidth := some w}

def WorkerName (column : Bool) (n : String) :=
  Symbol n ∨ column = true ∧ ∃ owner field, ColumnKey n owner field

theorem WorkerName.noIssuer (h : WorkerName column n) : '@' ∉ n.toList := by
  rcases h with plain | ⟨_,owner,field,rfl,h,f⟩
  · exact plain.noIssuer
  · simp
    exact ⟨h.noIssuer,f.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)⟩

private theorem name_iff : RawProc.tableName column s = .ok n ↔ WorkerName column s ∧ n = s := by
  let tagged := column && Vive.SourceSlots.columnName s
  have shape : tagged = true ↔ column = true ∧ ∃ owner field, ColumnKey s owner field := by
    simp only [tagged,Bool.and_eq_true,Header.columnName_iff]
  change (if tagged then .ok s else Vive.SourceSlots.declaration s) = .ok n ↔ _
  simp only [WorkerName,←shape]
  by_cases hit : tagged
  · simp [hit,eq_comm]
  · simp [hit,declaration_iff]

theorem raw_iff : RawProc.table ln hidden args column = .ok result ↔
    ∃ n wd s, args = [n,s] ∧ Spells s wd ∧ WorkerName column n ∧ result = raw ln hidden n wd := by
  constructor
  · intro h
    unfold RawProc.table at h
    split at h
    · obtain ⟨n,hit,more⟩ := bind_iff.mp h
      obtain ⟨valid,rfl⟩ := name_iff.mp hit
      obtain ⟨wd,w,last⟩ := bind_iff.mp more
      exact ⟨_,wd,_,rfl,width_iff.mp w,valid,(Except.ok.inj last).symm⟩
    · cases h
  · rintro ⟨n,wd,s,rfl,label,valid,rfl⟩
    simp [RawProc.table,name_iff.mpr ⟨valid,rfl⟩,width_iff.mpr label,
      raw,pure,Except.pure,bind,Except.bind]

def Tag (ws args : List String) := ws = "table"::args ∨ ws = "private"::"table"::args
def Head (ws : List String) := ∃ args, Tag ws args
def HeaderForm (ws : List String) (n : String) (w : WordWidth) (column := false) :=
  ∃ s, Tag ws [n,s] ∧ Spells s w ∧ WorkerName column n

theorem HeaderForm.head (h : HeaderForm ws n w column) : Head ws := by
  obtain ⟨_,tag,_⟩ := h
  exact ⟨_,tag⟩

theorem HeaderForm.unique (a : HeaderForm ws n w column) (b : HeaderForm ws m v other) : n = m ∧ w = v := by
  obtain ⟨x,tx,wx,_⟩ := a
  obtain ⟨y,ty,wy,_⟩ := b
  have same : n = m ∧ x = y := by rcases tx with rfl | rfl <;> simpa [Tag] using ty
  rw [same.2] at wx
  exact ⟨same.1,Except.ok.inj ((width_iff.mpr wx).symm.trans (width_iff.mpr wy))⟩

def body (path : String) (d : Declaration) := d.body.map (locatedLine path)
def pending (path : String) (d : Declaration) (n : String) (wd : WordWidth) :=
  {raw (locatedLine path d.header) d.isPrivate n wd with sourceName? := d.sourceName?,body := body path d}

private theorem branch (head : Tag d.header.words args) :
    Inputs.classify path d = .ok item ↔ ∃ x, RawProc.table (locatedLine path d.header) d.isPrivate args d.isColumn = .ok x ∧
      item = .proc {x with sourceName? := d.sourceName?,body := body path d} := by
  have same : (locatedLine path d.header).words = d.header.words := rfl
  rcases head with h | h
  all_goals
    simp [Inputs.classify,worker,Declaration.words,same,h,Vive.Frontend.Inputs.nominalHead,bind_iff,
      Linked.problem_iff,pure,Except.pure,body]
    exact exists_congr (fun _ => and_congr_right (fun _ => eq_comm))

theorem classify_iff (head : Head d.header.words) : Inputs.classify path d = .ok item ↔
    ∃ n w, HeaderForm d.header.words n w d.isColumn ∧ item = .proc (pending path d n w) := by
  constructor
  · obtain ⟨args,tag⟩ := head
    intro ok
    obtain ⟨_,read,rfl⟩ := (branch tag).mp ok
    obtain ⟨n,w,s,rfl,label,valid,rfl⟩ := raw_iff.mp read
    exact ⟨n,w,⟨s,tag,label,valid⟩,rfl⟩
  · rintro ⟨n,w,⟨s,tag,label,valid⟩,rfl⟩
    exact (branch tag).mpr ⟨_,raw_iff.mpr ⟨n,w,s,rfl,label,valid,rfl⟩,rfl⟩

end ViveProofs.CoreSyntax.Physical.Tables
