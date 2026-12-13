-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.HostEntry.Results
import ViveProofs.CoreSyntax.Body.Position
import ViveProofs.CoreSyntax.Linked.Program

/-! The runner binds the public declaration issued by the linked
    file frontend, before both admission and root specialization. -/
namespace ViveProofs.HostEntry
open Vive.Core Reference Vive.Frontend Result
open KeyLower (ports declaredPorts)
open KeyLower.Ports (Entry Canonical)

private theorem plain (none_ : d.byteMap = none) : Canonical d := by simp [Canonical,declaredPorts,none_]

private theorem map_spec (spec : MapSpec) (name origin loc v) : Canonical (spec.declaration name origin loc v) := by
  unfold Canonical MapSpec.declaration
  rw [KeyLower.map_ports]
  cases ip : spec.inPlace <;> simp [declaredPorts,MapSpec.procedure,ip,Id.run]

private theorem table_spec (read : WordTable.procedure name file loc private_ width rows sourceName = .ok d) : Canonical d := by
  obtain ⟨_,_,read⟩ := bind_ok read
  split at read <;> try contradiction
  cases read
  exact plain rfl

private theorem header (read : Header.read resolve imports loc file name private_ signature = .ok d) :
    d.byteMap = none := by
  unfold Header.read at read
  repeat' obtain ⟨_,_,read⟩ := bind_ok read
  cases read
  rfl

private theorem issued (read : procedure resolve rs fs file imports raw = .ok d) : Canonical d := by
  simp only [procedure,pure_bind,bind_pure] at read
  split at read
  · rename_i spec _
    cases read
    exact map_spec spec raw.name file raw.header.location raw.isPrivate
  split at read
  · exact table_spec (by simpa only [bind_pure] using read)
  obtain ⟨_,_,read⟩ := bind_ok read
  obtain ⟨_,made,read⟩ := bind_ok read
  have no := header (of_mapError made)
  split at read
  · cases read; exact plain no
  split at read
  · repeat' obtain ⟨_,_,read⟩ := bind_ok read
    cases read; exact plain no
  have preserved := congrArg Proc.byteMap (CoreSyntax.Body.finished read).header
  exact plain (preserved.trans no)

private theorem canonical (read : Vive.Frontend.fromFiles files = .ok source) (hit : d ∈ source.program.procs) : Canonical d := by
  obtain ⟨_,_,read⟩ := bind_ok read
  obtain ⟨_,_,read⟩ := bind_ok read
  obtain ⟨_,_,plan⟩ := CoreSyntax.Linked.parseLinked_iff.mp read
  obtain ⟨module_,_,file,_,decl,_,raw,_,built⟩ := plan.members.mp hit
  exact issued built

private theorem admits (read : Vive.Frontend.fromFiles files = .ok source)
    (ran : Vive.Compiler.fromFiles files = .ok p) : Vive.Core.check source.program = .ok p := by
  obtain ⟨ms,all_,decl⟩ := bind_ok read
  simpa [Vive.Compiler.fromFiles,Vive.Compiler.check,all_,decl,bind,Except.bind,pure,Except.pure] using ran

/-- A source declaration with an ordinary body and a host signature
    is a concrete public entry with no exclusive child parameters. -/
theorem public_header (read : d.hostEntryResults (byteSlices:=true) = .ok out)
    (ordinary : d.nativeLeaf = none) : Entry d := by
  unfold Proc.hostEntryResults at read
  obtain ⟨_,visible,read⟩ := bind_ok read
  have pub : d.isPrivate = false := by
    unfold Proc.checkHostEntry at visible
    cases flag : d.isPrivate <;> simp [flag] at visible
    rfl
    contradiction
  split at read
  · rename_i valid
    simp only [Bool.false_and,Bool.or_false,Bool.and_eq_true,List.all_eq_true] at valid
    refine ⟨by simpa using valid.1,pub,ordinary,?_⟩
    have plain_ (s : Slot) (mem : s ∈ d.args) : ExclusiveSlices.element? s.ty = none := by
      have allowed := valid.2 _ mem
      unfold ExclusiveSlices.element?
      split <;> try rfl
      rename_i t repr
      simp [repr,Ty.isScalar,Ty.isMemoryView,Ty.isByteView,Ty.isHostBorrow] at allowed
    cases eq : d.args with
    | nil => simp [ExclusiveSlices.children,eq]
    | cons x xs =>
      have no := plain_ x (by simp [eq])
      simp [ExclusiveSlices.children,eq,List.takeWhile,no]
  split at read <;> cases read

theorem lexical_parameters (read : Vive.Frontend.fromFiles files = .ok source)
    (compiled : Vive.Compiler.fromFiles files = .ok p) (hit : d ∈ source.program.procs) (header_ : Entry d)
    (made : prepareHostEntry p d.name = .ok e) : Parameters source.program.records d e.program.records e.proc.decl := by
  have checked := admits read compiled
  obtain ⟨q,lookup,leaf,layout⟩ := KeyLower.Ports.admitted checked hit header_
  have slots := (layout.trans (canonical read hit)).symm
  have records := findDecl?_perm (check_records checked) (check_records_distinct checked)
  exact (show Parameters source.program.records d p.records q.decl from ⟨records.symm,slots⟩).trans
    ((Prepared.checked made).parameters checked lookup leaf)

/-- All observations use the declared input and result positions of
    the public source procedure. This also covers scheduled executions. -/
theorem lexical_iff (read : Vive.Frontend.fromFiles files = .ok source) (compiled : Vive.Compiler.fromFiles files = .ok p)
    (hit : d ∈ source.program.procs) (header_ : Entry d) (made : prepareHostEntry p d.name = .ok e) :
    runHostObserved p d.name xs fuel policy = .ok (report,regions) ↔ DeclaredRun source.program.records d e xs fuel policy report regions :=
  (lexical_parameters read compiled hit header_ made).observed made

theorem declared_tags (read : Vive.Frontend.fromFiles files = .ok source) (compiled : Vive.Compiler.fromFiles files = .ok p)
    (made : prepareHostEntry p name = .ok e) (tags : Typed.WordTags source.program.records) : Typed.WordTags e.program.records := by
  obtain ⟨_,lower,same⟩ := (Prepared.checked made).specialized
  rw [←same]
  exact fun _ m => tags _ ((check_records (admits read compiled)).subset ((lowerKeys_records lower).subset m))

/-- At every fuel budget, a well-formed call to an ordinary entry in
    the producer fragment exhausts its fuel or reports the terminal
    result through the declared source interface. -/
theorem run_public (lib : Execution.Specialization.Library) (read : Vive.Frontend.fromFiles files = .ok source)
    (compiled : Vive.Compiler.fromFiles files = .ok p) (hit : d ∈ source.program.procs) (header_ : Entry d)
    (made : prepareHostEntry p d.name = .ok e) (fragment : ViveProofs.Typing.Producer.Fragment e.program)
    (ordinary : Typed.Unscheduled e.program) (tags : Typed.WordTags source.program.records)
    (values : ValidInputs source.program.records d.args xs) :
    runHostObserved p d.name xs fuel policy = .error "value execution exhausted its instruction fuel" ∨
      ∃ report regions, runHostObserved p d.name xs fuel policy = .ok (report,regions) ∧
        DeclaredRun source.program.records d e xs fuel policy report regions := by
  have params := lexical_parameters read compiled hit header_ made
  have sized := declared_tags read compiled made tags
  have outcome := run_compiled (fuel:=fuel) (policy:=policy) lib compiled made fragment sized ordinary (params.valid.mp values)
  cases done : runHostObserved p d.name xs fuel policy with
  | error msg => rw [done] at outcome; cases outcome; exact .inl rfl
  | ok value => exact .inr ⟨_,_,rfl,(params.observed made).mp done⟩

end ViveProofs.HostEntry
