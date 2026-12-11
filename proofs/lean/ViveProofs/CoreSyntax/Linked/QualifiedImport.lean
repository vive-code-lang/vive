-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Captured.Read
import ViveProofs.CoreSyntax.Linked.Libraries

/-! Trace a library import across file linking. A named file
    import carries the destination stored for its explicit alias
    or the last component of a valid module name. With
    an unqualified stock import the source words are retained. -/
namespace ViveProofs.CoreSyntax.Linked.Libraries
open Vive.Source (Declaration FileImport FileNames Instruction statement)
open Vive.Source.Targets (indices mapApplications mapInstruction)
open Vive.Std (Library)

private theorem noTarget (op : ws.head? = some "import") : indices ws = [] := by
  obtain ⟨_,rfl⟩ := List.head?_eq_some_iff.mp op
  rfl

private theorem stable {ws : List String} (input : Diagnostics.Captured.opcode ws = some "import") (f : String → Id String) :
    (mapApplications ws f).run = ws := by
  unfold mapApplications
  have none_ := noTarget input
  change indices (statement ws).2 = [] at none_
  simp [none_,Id.run]

private theorem targets {i : Instruction} {f : String → Id String} (hit : (mapInstruction i f).run.words = ["import",dep]) :
    i.words = ["import",dep] := by
  have op := (Diagnostics.Captured.instruction i f).op
  have before : Diagnostics.Captured.opcode i.words = some "import" := by
    rw [←op,hit]
    unfold Diagnostics.Captured.opcode Diagnostics.Captured.command
    rw [Body.statement_plain (by decide)]
    rfl
  cases i with
  | supplied c =>
    simp [Diagnostics.Captured.opcode,Diagnostics.Captured.command,Instruction.words,Call.Supplied.statement,Call.Supplied.body] at before
    exact ((Call.Supplied.direct c.mode).different _ (by decide) (by decide) before).elim
  | invoke c => simp [mapInstruction,Instruction.words,Id.run,pure,bind,Id.instMonad] at hit
  | text ws =>
    have eq : (mapInstruction (.text ws) f).run.words = ws := stable (ws := ws) before _
    exact eq.symm.trans hit

private theorem rename {ws : List String} (ne : kind ≠ "import")
    (hit : ws.set (ws.idxOf kind + 1) value = ["import",dep]) : ws = ["import",dep] := by
  have length_ := congrArg List.length hit
  simp only [List.length_set,List.length_cons,List.length_nil] at length_
  cases ws with
  | nil => contradiction
  | cons a ws =>
    have same : a = "import" := (List.cons.inj hit).1
    subst a
    have off : ("import" == kind) = false := Bool.eq_false_iff.mpr fun eq => ne (eq_of_beq eq).symm
    simp [List.idxOf_cons,off] at hit
    cases ws <;> simp_all

private theorem procedure {d : Declaration}
    (hit : (d.renameProcedure n).header.words = ["import",dep]) : d.header.words = ["import",dep] := by
  let kind := if d.words.head? == some "method" then "method" else "proc"
  have ne : kind ≠ "import" := by unfold kind; split <;> decide
  exact rename ne hit

inductive Reference (names : Option FileNames) (lib : Library) : List String → Prop where
  | direct : Reference names lib ["import",lib.name]
  | alias (get : names = some n) (form : Header.Visible ws ["import",dep,"as",qualifier])
      (resolves : n.imports[qualifier]! = lib.name) : Reference names lib ws
  | implicitAlias (get : names = some n) (form : Header.Visible ws ["import",dep])
      (named : ¬ FileImport.isPath dep)
      (valid : !Library.all.any (·.name == dep) && (dep.splitOn ".").all (Vive.Identifier.valid · true))
      (resolves : n.imports[(dep.splitOn ".").getLast!]! = lib.name) : Reference names lib ws

theorem Reference.literal (h : Reference none lib ws) : ws = ["import",lib.name] := by
  cases h with
  | direct => rfl
  | alias get | implicitAlias get => cases get

private theorem joined (names : FileNames) (has : d ∈ (names.link m).declarations.toList)
    (hit : d.header.words = ["import",lib.name]) :
    ∃ raw ∈ m.declarations.toList, Reference (some names) lib raw.header.words := by
  simp only [FileNames.link,Id.run,pure,bind,Id.instMonad,Array.toList_map] at has
  obtain ⟨raw,member,rfl⟩ := List.mem_map.mp has
  refine ⟨raw,member,?_⟩
  split at hit
  · rename_i qualifier row
    have bare := Header.declaration_visible raw
    have resolves : names.imports[qualifier]! = lib.name := (List.cons.inj (List.cons.inj hit).2).1
    unfold FileImport.parse? at row
    split at row
    · rename_i name alias words_
      rw [words_] at bare
      cases Option.some.inj row
      exact .alias rfl bare resolves
    · rename_i name words_
      rw [words_] at bare
      split at row
      · cases row
      dsimp only at row
      split at row
      · rename_i named valid
        cases Option.some.inj row
        exact .implicitAlias rfl bare named valid resolves
      · cases row
    · cases row
  split at hit
  · split at hit
    · change raw.header.words = _ at hit
      rw [hit]; exact .direct
    · rw [procedure hit]; exact .direct
  have original : raw.header.words = _ := targets hit
  rw [original]; exact .direct

theorem relinked (member : d ∈ (Diagnostics.Captured.relink files path m).declarations.toList)
    (hit : d.header.words = ["import",lib.name]) :
    ∃ raw ∈ m.declarations.toList, Reference files.names[path]? lib raw.header.words := by
  unfold Diagnostics.Captured.relink at member
  cases scope_ : files.names[path]?
  · simp only [scope_,Option.elim] at member
    exact ⟨d,member,by rw [hit]; exact .direct⟩
  · simp only [scope_,Option.elim] at member
    exact joined _ member hit

end ViveProofs.CoreSyntax.Linked.Libraries
