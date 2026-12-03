-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Tables.Procedure
import ViveProofs.CoreSyntax.Linked.Source
import ViveProofs.CoreSyntax.Header.Names

/-! Literal tables are ordinary workers in the linked inventory.
    Visibility and the original declaration body travel with the
    pending table through classification. -/
namespace ViveProofs.CoreSyntax.Physical.Tables
open Vive.Core (WordWidth Line tableWidth WordTable)
open Vive.Core.Syntax (RawProc)
open Vive.Source (Declaration)
open Vive.Frontend (locatedLine Inputs)
open Vive.Frontend.Inputs (worker)
open Header (Name identifier_iff bind_iff)

def spelling : WordWidth → String
  | .u8 => "u8" | .u16 => "u16" | .u32 => "u32" | .u64 => "u64"

theorem width_iff : tableWidth s = .ok wd ↔ s = spelling wd := by
  constructor
  · intro h
    unfold tableWidth at h
    split at h <;> cases h <;> rfl
  · intro e; subst s
    cases wd <;> rfl

def raw (ln : Line) (hidden : Bool) (n : String) (w : WordWidth) : RawProc :=
  {header := ln,name := n,sig := [],isPrivate := hidden,tableWidth := some w}

theorem raw_iff : RawProc.table ln hidden args = .ok result ↔
    ∃ n wd, args = [n,spelling wd] ∧ Name n ∧ result = raw ln hidden n wd := by
  constructor
  · intro h
    unfold RawProc.table at h
    split at h
    · obtain ⟨n,hit,more⟩ := bind_iff.mp h
      obtain ⟨valid,rfl⟩ := identifier_iff.mp hit
      obtain ⟨wd,w,last⟩ := bind_iff.mp more
      rw [width_iff.mp w]
      exact ⟨_,wd,rfl,valid,(Except.ok.inj last).symm⟩
    · cases h
  · rintro ⟨n,wd,rfl,valid,rfl⟩
    simp [RawProc.table,identifier_iff.mpr ⟨valid,rfl⟩,width_iff.mpr (rfl : spelling wd = spelling wd),
      raw,pure,Except.pure,bind,Except.bind]

def Tag (ws args : List String) := ws = "table"::args ∨ ws = "private"::"table"::args
def Head (ws : List String) := ∃ args, Tag ws args
def HeaderForm (ws : List String) (n : String) (w : WordWidth) := Tag ws [n,spelling w] ∧ Name n

def body (path : String) (d : Declaration) := d.body.map (locatedLine path)
def pending (path : String) (d : Declaration) (n : String) (wd : WordWidth) :=
  {raw (locatedLine path d.header) d.isPrivate n wd with body := body path d}

private theorem branch (head : Tag d.header.words args) :
    Inputs.classify path d = .ok item ↔ ∃ x, RawProc.table (locatedLine path d.header) d.isPrivate args = .ok x ∧
      item = .proc {x with body := body path d} := by
  have same : (locatedLine path d.header).words = d.header.words := rfl
  rcases head with h | h
  all_goals
    simp [Inputs.classify,worker,Declaration.words,same,h,Vive.Frontend.Inputs.nominalHead,bind_iff,
      Linked.problem_iff,pure,Except.pure,body]
    exact exists_congr (fun _ => and_congr_right (fun _ => eq_comm))

theorem classify_iff (head : Head d.header.words) : Inputs.classify path d = .ok item ↔
    ∃ n w, HeaderForm d.header.words n w ∧ item = .proc (pending path d n w) := by
  constructor
  · obtain ⟨args,tag⟩ := head
    intro ok
    obtain ⟨_,read,rfl⟩ := (branch tag).mp ok
    obtain ⟨n,w,rfl,valid,rfl⟩ := raw_iff.mp read
    exact ⟨n,w,⟨tag,valid⟩,rfl⟩
  · rintro ⟨n,w,⟨tag,valid⟩,rfl⟩
    exact (branch tag).mpr ⟨_,raw_iff.mpr ⟨n,w,rfl,valid,rfl⟩,rfl⟩

end ViveProofs.CoreSyntax.Physical.Tables
