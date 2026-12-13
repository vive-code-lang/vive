-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Original.Rows

/-! Assemble a complete derivation of the original procedure
    interval, including packed labels, newlines and its end marker. -/
namespace ViveProofs.CoreSyntax.StorageOp.Original
open Vive.Core
open File (written)
open Ebnf (Reference Represented Written)
open Ebnf.Ordinary (Prefix)
open Ebnf.StorageProc (printed)
open Vive.Source.Rows (Row)

private theorem head (prefix_ : Ebnf.Ordinary.Prefix d) (site : File.Interval file hd rows d)
    (worker : Linked.AuthoredWorker ms v m d p) : Ebnf.StorageProc.Head (written hd) := by
  obtain ⟨proc,opened,shape⟩ := site.declared
  obtain ⟨_,parsed,_,name⟩ := worker.toWorker.identity
  cases Option.some.inj (opened.symm.trans parsed)
  let raw := File.header (File.headerAt file hd)
  have h : raw.words.head? = some "proc" := by
    have op : d.words.head? = some "proc" := prefix_.physical.block
    simp only [Vive.Source.Declaration.words,site.opening] at op
    exact op
  have read : raw.parseProcedure = .ok proc := (Header.declared_iff rfl).mpr shape
  exact ⟨_,_,(Ebnf.StorageProc.start_iff raw).mp ⟨h,read,Types.declaredProc_iff.mpr name⟩⟩

private theorem body (r : Reference md) (site : File.Interval file hd rows d) (w : Linked.AuthoredWorker ms v m d p)
    (all : Rows rows) (commands : Commands r.rules rows) :
    Represented r.rules (.ref "storage-body") ((rows.map written).flatMap printed) := by
  have initial : Represented r.rules Ebnf.StorageProc.directives [] :=
    Represented.repeated ([] : List (List String)) printed (by simp)
  have lines : Represented r.rules Ebnf.StorageProc.lines ((rows.map written).flatMap printed) := by
    apply Represented.repeated
    intro ws mem
    obtain ⟨row,pos,rfl⟩ := List.mem_map.mp mem
    exact Represented.ofWords (writtenRow r w site all commands row pos)
  open Ebnf.StorageProc in
  exact Represented.ref (r.procedures "storage-body" Ebnf.StorageProc.body (by simp [shapes])) (initial.seq lines).left

structure Parameters (d : Proc) : Prop where
  values : d.valueInputs = []
  flat : ExclusiveSlices.NoChildren d
  scalar : d.floatFamily = false

def Complete (g : Grammar.Rules) (hd : Row) (rows : List Row) :=
  Represented g (.ref "storage-proc") (Ebnf.StorageProc.words (written hd) (rows.map written))

theorem complete (r : Reference md) (prefix_ : Ebnf.Ordinary.Prefix d) (site : File.Interval file hd rows d)
    (worker : Linked.AuthoredWorker ms v m d p) (run : Bound.Observed r.rules o p)
    (all : Rows rows) (src : Parameters p) : Complete r.rules hd rows := by
  have every := admitted run worker site (profile site worker all src.values) src.flat src.scalar
  have rest := body r site worker all every
  obtain ⟨_,_,start⟩ := head prefix_ site worker
  have begin_ := r.procedureRules.head start
  have finish : Represented r.rules Ebnf.StorageProc.close ["end","\n"] := Represented.ofWords ((Written.lit "end").seq Written.nl)
  refine Represented.ref (r.procedures "storage-proc" Ebnf.StorageProc.block (by simp [Ebnf.StorageProc.shapes])) ?_
  rw [Ebnf.StorageProc.words,List.append_assoc]
  exact begin_.seq (rest.seq finish)

end ViveProofs.CoreSyntax.StorageOp.Original
