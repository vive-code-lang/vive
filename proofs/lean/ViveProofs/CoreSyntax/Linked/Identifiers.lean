-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Linked.Classification
import ViveProofs.CoreSyntax.Physical.Maps.Header
import ViveProofs.CoreSyntax.Physical.Tables.Source

/-! Every procedure in the linked declaration inventory has a Core
    identifier or a family-qualified column name. Ordinary forms derive theirs from the parsed procedure
    name, tables from their physical header and maps from each concrete
    layout instance that enters the inventory. -/
namespace ViveProofs.CoreSyntax.Linked
open Vive.Core
open Vive.Core.Syntax (RawProc)
open Vive.Frontend (Vocabulary Inputs locatedLine)
open Vive.Source (Declaration)
open Physical.Tables (WorkerName)

def WorkerTag (d : Declaration) :=
  d.words.headD "" ∈ ["proc","method","table","map","ambient","asm","extern"]

structure WorkerHeader (file : String) (d : Declaration) (q : Proc) : Prop where
  tag : WorkerTag d
  name : WorkerName d.isColumn q.name
  owner : q.origin = file
  position : q.location = (locatedLine file d.header).location
  privacy : q.isPrivate = d.isPrivate

private structure Pending (ln : Line) (hidden column : Bool) (r : RawProc) : Prop where
  header : r.header = {ln with issuers := r.header.issuers}
  privacy : r.isPrivate = hidden
  name : (r.worker matches .map _ | .table _) → WorkerName column r.name

private theorem ambient (ok : RawProc.ambient ln n spelling expr = .ok r) : Pending ln true column r := by
  unfold RawProc.ambient at ok
  repeat' obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  cases ok
  exact ⟨rfl,rfl,by simp [RawProc.native]⟩

private theorem assembly (ok : RawProc.assembly ln args body given = .ok r) : Pending ln true column r := by
  unfold RawProc.assembly at ok
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  dsimp only at ok
  split at ok <;> try contradiction
  repeat' obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  cases ok
  exact ⟨rfl,rfl,by simp [RawProc.native]⟩

private theorem worker (ok : Inputs.worker file d = .ok r) :
    WorkerTag d ∧ Pending (locatedLine file d.header) d.isPrivate d.isColumn r := by
  unfold Inputs.worker at ok
  dsimp only at ok
  have words : (locatedLine file d.header).words = d.header.words := rfl
  rw [words] at ok
  split at ok <;> try contradiction
  all_goals
    rename_i h
    refine ⟨by simp [WorkerTag,Declaration.words,h],?_⟩
  case h_1 | h_2 =>
    obtain ⟨hd,_,form,_,rfl⟩ := Physical.Maps.mapping_iff.mp (problem_iff.mp ok)
    exact ⟨rfl,rfl,fun _ => .inl form.2.2.1⟩
  case h_3 | h_4 =>
    obtain ⟨_,h,ok⟩ := Result.bind_ok ok
    obtain ⟨_,_,_,_,_,valid,rfl⟩ := Physical.Tables.raw_iff.mp (problem_iff.mp h)
    cases ok
    exact ⟨rfl,rfl,fun _ => valid⟩
  case h_5 =>
    have pub : d.isPrivate = true := by simp [Declaration.isPrivate,h]
    rw [pub]
    exact ambient (problem_iff.mp ok)
  case h_6 =>
    have pub : d.isPrivate = true := by simp [Declaration.isPrivate,h]
    rw [pub]
    exact assembly (problem_iff.mp ok)
  case h_7 | h_8 | h_9 | h_10 =>
    obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    cases ok
    exact ⟨rfl,rfl,by simp⟩

private theorem classified_name (ok : Inputs.classify file d = .ok (.proc r)) :
    WorkerTag d ∧ Pending (locatedLine file d.header) d.isPrivate d.isColumn r := by
  simp only [Inputs.classify,pure_bind] at ok
  split at ok
  · rename_i head
    have tag : WorkerTag d := by cases words : d.words <;> simp_all [WorkerTag]
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    exact ⟨tag,rfl,rfl,by simp [Inputs.ordinary]⟩
  split at ok <;> try cases ok
  split at ok
  all_goals first
    | cases ok
    | (obtain ⟨_,h,ok⟩ := Result.bind_ok ok; cases ok; exact worker h)
    | (unfold Inputs.importItem at ok; split at ok <;> first | cases ok | split at ok <;> cases ok)

private theorem checked (tag : WorkerTag d) (src : Pending (locatedLine f.path d.header) d.isPrivate d.isColumn raw)
    (run : read v f raw = .ok p) : WorkerHeader f.path d p := by
  have loc := congrArg Line.location src.header
  unfold read Vive.Frontend.procedure Vive.Frontend.Vocabulary.scoped at run
  cases route : raw.worker <;> simp only [route,bind_assoc,pure_bind] at run
  case map spec =>
    cases run
    exact ⟨tag,src.name (by simp [route]),rfl,loc,src.privacy⟩
  case table w =>
    unfold WordTable.procedure at run
    obtain ⟨_,_,run⟩ := Result.bind_ok run
    split at run <;> cases run
    exact ⟨tag,src.name (by simp [route]),rfl,loc,src.privacy⟩
  all_goals
    obtain ⟨q,head,run⟩ := Result.bind_ok run
    obtain ⟨_,frame⟩ := Resolved.read_iff.mp (problem_iff.mp head)
    obtain ⟨_,_,_,h,_⟩ := frame.parameters
    have valid : WorkerName d.isColumn q.name := .inl h.name
    have file := congrArg Proc.origin frame.result
    have line := (congrArg Proc.location frame.result).trans loc
    have privacy := (congrArg Proc.isPrivate frame.result).trans src.privacy
  case code =>
    have before := (Body.finished run).header
    have eq := congrArg Proc.name before
    have named : p.name = q.name := eq
    refine ⟨tag,named.symm ▸ valid,?_,?_,?_⟩
    · exact (congrArg Proc.origin before).trans file
    · exact (congrArg Proc.location before).trans line
    · exact (congrArg Proc.isPrivate before).trans privacy
  all_goals
    repeat' obtain ⟨_,_,run⟩ := Result.bind_ok run
    cases run; exact ⟨tag,valid,file,line,privacy⟩

theorem Emits.workerHeader (h : Emits v f d p) : WorkerHeader f.path d p := by
  obtain ⟨_,raw,ok⟩ := h
  obtain ⟨tag,head⟩ := classified_name raw
  exact checked tag head ok

theorem Plan.identifier (h : Plan modules files v out) (mem : q ∈ out.program.procs) : WorkerName true q.name := by
  obtain ⟨_,_,_,_,_,_,e⟩ := h.members.mp mem
  exact e.workerHeader.name.imp_right fun key => ⟨rfl,key.2⟩

theorem names (ok : Vive.Frontend.parseLinked modules = .ok src) (mem : q ∈ src.program.procs) : WorkerName true q.name :=
  let ⟨_,_,plan⟩ := parseLinked_iff.mp ok
  plan.identifier mem

end ViveProofs.CoreSyntax.Linked
