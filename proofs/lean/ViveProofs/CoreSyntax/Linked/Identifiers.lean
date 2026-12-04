-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Linked.Classification
import ViveProofs.CoreSyntax.Physical.Maps.Instances
import ViveProofs.CoreSyntax.Physical.Tables.Source

/-! Every procedure in the linked declaration inventory has a Core
    identifier. Ordinary forms derive theirs from the parsed procedure
    name, tables from their physical header and maps from each concrete
    layout instance that enters the inventory. -/
namespace ViveProofs.CoreSyntax.Linked
open Vive.Core
open Vive.Core.Syntax (RawProc)
open Vive.Frontend (Vocabulary Inputs locatedLine)
open Vive.Source (Declaration)
open Header (Name)

private theorem identifier (v : Types.Head chars n args) : Name n := by
  cases v with
  | slice =>
    open Grammar.Lexical in
      change Initial 's' ∧ ∀ c ∈ ['l','i','c','e'], Subsequent c true
      simp [Initial,Subsequent] <;> decide
  | atom _ h | app _ h _ => exact h.2.2

def WorkerTag (d : Declaration) :=
  d.words.headD "" ∈ ["proc","method","table","map","ambient","asm","foreign"]

structure WorkerHeader (file : String) (d : Declaration) (q : Proc) : Prop where
  tag : WorkerTag d
  name : Name q.name
  owner : q.origin = file
  position : q.location = (locatedLine file d.header).location
  privacy : q.isPrivate = d.isPrivate

private structure Pending (ln : Line) (hidden : Bool) (r : RawProc) : Prop where
  header : r.header = ln
  privacy : r.isPrivate = hidden
  name : r.byteMap.isSome ∨ r.tableWidth.isSome → Name r.name

private theorem ambient (ok : RawProc.ambient ln n spelling expr = .ok r) : Pending ln true r := by
  unfold RawProc.ambient at ok
  repeat' obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  cases ok
  exact ⟨rfl,rfl,by simp⟩

private theorem assembly (ok : RawProc.assembly ln args body = .ok r) : Pending ln true {r with frame := f} := by
  unfold RawProc.assembly at ok
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  dsimp only at ok
  split at ok <;> try contradiction
  repeat' obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  cases ok
  exact ⟨rfl,rfl,by simp⟩

private theorem worker (ok : Inputs.worker file d = .ok r) :
    WorkerTag d ∧ Pending (locatedLine file d.header) d.isPrivate r := by
  unfold Inputs.worker at ok
  dsimp only at ok
  have words : (locatedLine file d.header).words = d.header.words := rfl
  rw [words] at ok
  split at ok <;> try contradiction
  all_goals
    rename_i h
    refine ⟨by simp [WorkerTag,Declaration.words,h],?_⟩
  case h_1 | h_2 =>
    cases ok
    exact ⟨rfl,by simp [RawProc.pendingMap,Declaration.isPrivate,h],by simp [RawProc.pendingMap]⟩
  case h_3 | h_4 =>
    obtain ⟨_,h,ok⟩ := Result.bind_ok ok
    obtain ⟨_,_,_,valid,rfl⟩ := Physical.Tables.raw_iff.mp (problem_iff.mp h)
    cases ok
    exact ⟨rfl,rfl,fun _ => valid⟩
  case h_5 =>
    have pub : d.isPrivate = true := by simp [Declaration.isPrivate,h]
    rw [pub]
    exact ambient (problem_iff.mp ok)
  case h_6 =>
    have pub : d.isPrivate = true := by simp [Declaration.isPrivate,h]
    rw [pub]
    obtain ⟨_,h,ok⟩ := Result.bind_ok ok
    cases ok
    exact assembly (problem_iff.mp h)
  case h_7 | h_8 =>
    obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    cases ok
    exact ⟨rfl,rfl,by simp⟩
  all_goals cases ok; exact ⟨rfl,rfl,by simp⟩

private theorem classified_name (ok : Inputs.classify file d = .ok (.proc r)) :
    WorkerTag d ∧ Pending (locatedLine file d.header) d.isPrivate r := by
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

private theorem expanded_name (src : Pending ln hide r) (made : Expands v r raw) : Pending ln hide raw := by
  obtain ⟨items,done,mem⟩ := made
  cases args : r.mapArgs
  · simp only [Vocabulary.expand,args] at done
    cases done
    cases List.mem_singleton.mp mem
    exact src
  · simp only [Vocabulary.expand,args,problem_iff] at done
    unfold RawProc.expandMap at done
    obtain ⟨_,_,more⟩ := Result.bind_ok done
    obtain ⟨_,used,done⟩ := Result.bind_ok more
    cases done
    obtain ⟨u,m,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,_,each⟩ := Physical.Maps.instances_iff.mp used
    obtain ⟨_,_,_,valid,_⟩ := each.right m
    exact ⟨src.header,src.privacy,fun _ => valid⟩

private theorem checked (tag : WorkerTag d) (src : Pending (locatedLine f.path d.header) d.isPrivate raw)
    (run : read v f raw = .ok p) : WorkerHeader f.path d p := by
  have loc := congrArg Line.location src.header
  unfold read Vive.Frontend.procedure at run
  cases m : raw.byteMap <;> simp only [m,pure_bind] at run
  case some spec =>
    cases run
    exact ⟨tag,src.name (.inl (by simp [m])),rfl,loc,src.privacy⟩
  cases t : raw.tableWidth <;> simp only [t,pure_bind,bind_pure] at run
  case some w =>
    unfold WordTable.procedure at run
    obtain ⟨_,_,run⟩ := Result.bind_ok run
    split at run <;> cases run
    exact ⟨tag,src.name (.inr (by simp [t])),rfl,loc,src.privacy⟩
  obtain ⟨_,_,run⟩ := Result.bind_ok run
  obtain ⟨q,head,run⟩ := Result.bind_ok run
  obtain ⟨_,frame⟩ := Resolved.read_iff.mp (problem_iff.mp head)
  obtain ⟨_,_,_,_,h,_⟩ := frame.parameters
  have valid : Name q.name := identifier h
  have file := congrArg Proc.origin frame.result
  have line := (congrArg Proc.location frame.result).trans loc
  have privacy := (congrArg Proc.isPrivate frame.result).trans src.privacy
  cases meth : raw.isMethod <;> simp only [meth,Bool.false_eq_true,if_true,if_false,pure_bind] at run
  case true => cases run;exact ⟨tag,valid,file,line,privacy⟩
  cases leaf : raw.nativeLeaf <;> simp only [leaf,pure_bind] at run
  · have before := (Body.finished run).header
    have eq := congrArg Proc.name before
    have named : p.name = q.name := eq
    refine ⟨tag,named.symm ▸ valid,?_,?_,?_⟩
    · exact (congrArg Proc.origin before).trans file
    · exact (congrArg Proc.location before).trans line
    · exact (congrArg Proc.isPrivate before).trans privacy
  · obtain ⟨_,_,run⟩ := Result.bind_ok run
    obtain ⟨_,_,run⟩ := Result.bind_ok run
    cases run; exact ⟨tag,valid,file,line,privacy⟩

theorem Emits.workerHeader (h : Emits v f d p) : WorkerHeader f.path d p := by
  obtain ⟨_,_,raw,exp,ok⟩ := h
  obtain ⟨tag,head⟩ := classified_name raw
  exact checked tag (expanded_name head exp) ok

theorem Plan.identifier (h : Plan modules files v out) (mem : q ∈ out.program.procs) : Name q.name := by
  obtain ⟨_,_,_,_,_,_,e⟩ := h.members.mp mem
  exact e.workerHeader.name

theorem names (ok : Vive.Frontend.parseLinked modules = .ok src) (mem : q ∈ src.program.procs) : Name q.name :=
  let ⟨_,_,plan⟩ := parseLinked_iff.mp ok
  plan.identifier mem

end ViveProofs.CoreSyntax.Linked
