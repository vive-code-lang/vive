-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Signatures.Bound
import ViveProofs.Diagnostics.SourceRows.Allocated
import Vive.Core.Check.Contract

/-! VC-018. Trace every allocated fault back through the entire input program of the checker. -/
namespace ViveProofs.Diagnostics.Signatures
open Vive.Core

private theorem declared (rs) (d : Proc) : Clone.Header d (Admission.declaredContract rs d) := by
  unfold Admission.declaredContract
  split <;> exact ⟨rfl,rfl,rfl⟩

private theorem header {o : Admission.Origin} (run : Admission.resolveBody o.source o.scope o.raw.methods d = .ok b)
    (frame : o.Frame worker (o.candidate b)) : Clone.Header d worker.decl := by
  have named := (b.elaborate_contract (callees := o.batch.callees) (quiet := o.batch.withoutErr)).trans
    (Admission.resolveBody_contract run)
  have last := congrArg Admission.contract frame.decl
  have eq : Admission.contract worker.decl = Admission.declaredContract o.source.records d := last.trans named
  have src := declared o.source.records d
  rw [←eq] at src
  exact src

private theorem rows {o : Admission.Origin} {s : Sites.Path o} (frame : o.Frame worker s.candidate) :
    SourceRows.All (SourceRows.Source s.input) worker.decl.body := by
  have same := congrArg Proc.body frame.decl
  change worker.decl.body = s.candidate.decl.body at same
  rw [same]
  intro row mem
  obtain ⟨i,hit⟩ := Array.mem_iff_getElem?.mp mem
  have bound : i < s.candidate.code.size := by rw [s.candidateWidth]; exact (Array.getElem?_eq_some_iff.mp hit).1
  exact SourceRows.route (s.route (Sites.get (getElem?_pos s.candidate.code i bound) hit))

private theorem selectedFrame {o : Admission.Origin} {s : Sites.Path o} (accepted : o.Produces p concrete excluded graph)
    (frame : o.Frame worker s.candidate) : Issued p.procs [] worker.decl :=
  (supplied accepted _ s.member).after (.carried (header s.read frame) (rows frame))

theorem issued {o : Admission.Origin} (accepted : o.Produces p concrete excluded graph)
    (hit : q ∈ graph.procs) : Issued p.procs [] q.decl := by
  obtain ⟨d,src,b,run,frame⟩ := accepted.frame hit
  rcases Sites.resolvedPath src run with ⟨_,same⟩|⟨s,rfl⟩
  · have old := congrArg Proc.body frame.decl
    exact (supplied accepted _ src).after (.same (header run frame) (old.trans same))
  · exact selectedFrame accepted frame

theorem linked {o : Admission.Origin} {s : Sites.Path o} (accepted : o.Produces p concrete excluded graph)
    (frame : o.Frame worker s.candidate) : Linked p.procs worker.decl := (selectedFrame accepted frame).linked

theorem member {o : Admission.Origin} (accepted : o.Produces p concrete excluded graph)
    (hit : q ∈ graph.procs) : Linked p.procs q.decl := (issued accepted hit).linked

/-- The location of every checked PC is a source header or instruction
    of the supplied program, or one of the two shared slice intrinsics. -/
theorem checked_site {i : Nat} (run : check p = .ok g) (mem : q ∈ g.procs) (hit : q.code[i]? = some op) :
    ∃ row, q.decl.body[i]? = some row ∧ OriginSite p.procs row.location := by
  obtain ⟨_,accepted⟩ := check_bodies run
  obtain ⟨_,_,_,row,_,line,_⟩ := Sites.issued accepted mem hit
  refine ⟨row,line,?_⟩
  simpa using (issued accepted mem).site (Position.row (Array.mem_of_getElem? line))

/-- The original declaration and instruction position that supplied
    the allocated fault. The source and allocated rows agree on their
    entire lexical payload, including the operation and location. -/
structure FaultAt (p : Program) (target : Proc) (pc : Nat) where
  declaration : Proc
  member : declaration ∈ p.procs
  related : Retains declaration target
  index : Nat
  line : Line
  inputRow : declaration.body[index]? = some line
  spelling : line.words = ["fault"]
  current : Line
  outputRow : target.body[pc]? = some current
  matches_ : lexical line = lexical current

theorem FaultAt.location (site : FaultAt p q pc) : site.line.location = site.current.location := by
  have eq := congrArg Line.location site.matches_
  exact eq

theorem FaultAt.header (site : FaultAt p q pc) : Clone.Header site.declaration q := site.related.header

theorem Linked.faultAt {p : Program} {pc : Nat} (link : Linked p.procs q)
    (hit : q.body[pc]? = some row) (words : row.words = ["fault"]) : Nonempty (FaultAt p q pc) := by
  obtain ⟨d,m,h,i,src,earlier,eq⟩ := link.source hit words
  exact ⟨⟨d,m,h,i,src,earlier,(congrArg Line.words eq).trans words,row,hit,eq⟩⟩

theorem fault {o : Admission.Origin} {pc : Nat} (accepted : o.Produces p concrete excluded graph)
    (mem : q ∈ graph.procs) (hit : q.code[pc]? = some .fault) : Nonempty (FaultAt p q.decl pc) := by
  obtain ⟨s,frame,idx,row,_,words,found⟩ := SourceRows.fault accepted mem hit
  exact Linked.faultAt (linked accepted frame) found words

/-- A checked fault comes from an explicit fault token in an input
    procedure, with exactly the same lexical name, file and position. -/
theorem checked {pc : Nat} (run : check p = .ok g) (mem : q ∈ g.procs) (hit : q.code[pc]? = some .fault) :
    Nonempty (FaultAt p q.decl pc) := by
  obtain ⟨_,accepted⟩ := check_bodies run
  exact fault accepted mem hit

theorem rechecked {pc : Nat} {img : KeyLower.ConcreteImage} (run : img.recheck = .ok g)
    (mem : q ∈ g.procs) (hit : q.code[pc]? = some .fault) : Nonempty (FaultAt img.program q.decl pc) := by
  obtain ⟨_,accepted⟩ := img.recheck_bodies run
  exact fault accepted mem hit

/-- For a worker that actually issues a host fault, recover the row
    of the concrete program supplied to ordinary rechecking. -/
theorem concrete (site : Sites.FaultRow original root target pc) :
    Nonempty (FaultAt site.recheck.image.program target.decl pc) := by
  have kept := linked site.accepted site.frame
  exact Linked.faultAt (kept.after (.same site.retained.header site.retained.body)) site.current site.words

end ViveProofs.Diagnostics.Signatures
