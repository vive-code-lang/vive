-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Captured.Rebound
import ViveProofs.CoreSyntax.Linked.Renames
import ViveProofs.CoreSyntax.Header.Physical
import ViveProofs.CoreSyntax.Import.Grammar
import ViveProofs.CoreSyntax.Linked.Libraries

/-! Trace a library import across file linking. A named file
    import carries the destination stored for its alias. With
    an unqualified stock import the source words are retained. -/
namespace ViveProofs.CoreSyntax.Linked.Libraries
open Vive.Source (Declaration FileNames Instruction statement)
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

private theorem targets (bound : FileNames.bindLine calls site f = .ok out)
    (hit : out.words = ["import",dep]) : site.words = ["import",dep] := by
  obtain ⟨g,rfl⟩ := Diagnostics.Captured.rebound bound
  have op := (Diagnostics.Captured.rebind_same site g).op
  have before : Diagnostics.Captured.opcode site.words = some "import" := by
    rw [←op,hit]
    unfold Diagnostics.Captured.opcode Diagnostics.Captured.command
    rw [Body.statement_plain (by decide)]
    rfl
  cases kind : site.content with
  | supplied c =>
    simp [Vive.Source.Line.words,kind,Diagnostics.Captured.opcode,Diagnostics.Captured.command,Instruction.words,
          Call.Supplied.statement,Call.Supplied.body] at before
    exact ((Call.Supplied.direct c.mode).different _ (by decide) (by decide) before).elim
  | invoke c =>
    simp [Vive.Source.Line.words,kind,Instruction.words,Diagnostics.Captured.opcode,Diagnostics.Captured.command] at before
    rw [Body.statement_plain (by decide)] at before
    exact (show some "call" ≠ some "import" from by decide) before |>.elim
  | text ws =>
    have he : site.words = ws := by simp [Vive.Source.Line.words,kind,Instruction.words]
    rw [he] at before ⊢
    simpa [Diagnostics.Captured.rebind,Vive.Source.Line.words,kind,Instruction.words,stable before g] using hit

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
  let kind := match d.words with
    | "method" :: _ => "method"
    | "map" :: _ => "map"
    | _ => "proc"
  have ne : kind ≠ "import" := by unfold kind; split <;> decide
  exact rename ne hit

inductive Reference (names : Option FileNames) (lib : Library) : List String → Prop where
  | direct : Reference names lib ["import",lib.name]
  | alias (get : names = some n) (header : Header.Visible ws words)
      (form : Import.Form line words dep) (named : dep.alias = some qualifier)
      (resolves : n.imports.getD qualifier dep.name = lib.name) : Reference names lib ws

theorem Reference.literal (h : Reference none lib ws) : ws = ["import",lib.name] := by
  cases h with
  | direct => rfl
  | alias get => cases get

private theorem late {ws : List String} (hit : ws.set i value = ["import",dep]) (bound : 2 ≤ i) :
    ws = ["import",dep] := by
  have size := congrArg List.length hit
  simp only [List.length_set,List.length_cons,List.length_nil] at size
  rw [List.set_eq_of_length_le (by omega)] at hit
  exact hit

private theorem callback {f : String → Except String String}
    (mapped : Declaration.mapCallback src f = .ok d) (hit : d.header.words = ["import",dep]) :
    src.header.words = ["import",dep] := by
  unfold Declaration.mapCallback at mapped
  dsimp only at mapped
  repeat' first
    | split at mapped <;> try simp only [pure_bind] at mapped
    | obtain ⟨_,_,mapped⟩ := Vive.Core.Result.bind_ok mapped
    | (cases mapped; exact hit)
  all_goals cases mapped; exact late hit (by omega)

theorem joined (linked : (names : FileNames).link m calls = .ok out)
    (has : d ∈ out.declarations.toList) (hit : d.header.words = ["import",lib.name]) :
    ∃ raw ∈ m.declarations.toList, Reference (some names) lib raw.header.words := by
  obtain ⟨raw,member,read⟩ := (link_rows linked).2.member has
  refine ⟨raw,member,?_⟩
  unfold FileNames.linkDeclaration at read
  dsimp only at read
  split at read
  · cases read; rw [hit]; exact .direct
  split at read
  · rename_i label alias shape
    cases read
    have form := Import.Form.aliased (line := raw.header.number) (name := label) (alias := alias)
    rw [←shape] at form
    exact .alias rfl (Header.declaration_visible raw) form rfl (List.cons.inj (List.cons.inj hit).2).1
  split at read
  · cases read; have eq : 3 = 2 := congrArg List.length hit; omega
  split at read
  · cases read
    rw [rename (kind := "table") (by decide) hit]; exact .direct
  simp only [pure_bind] at read
  obtain ⟨renamed,got,read⟩ := Vive.Core.Result.bind_ok read
  have direct (ok : renamed.header.words = ["import",lib.name]) : Reference (some names) lib raw.header.words := by
    rw [callback got ok]; exact .direct
  split at read
  case' isFalse =>
    split at read
    case' isTrue => obtain ⟨sites,_,read⟩ := Vive.Core.Result.bind_ok read
    all_goals obtain ⟨sites,_,read⟩ := Vive.Core.Result.bind_ok read
  all_goals
    obtain ⟨body,_,read⟩ := Vive.Core.Result.bind_ok read
    obtain ⟨frame,_,read⟩ := Vive.Core.Result.bind_ok read
    split at read
    · split at read <;> cases read
      · exact direct hit
      · exact direct (procedure hit)
    · obtain ⟨site,bound,read⟩ := Vive.Core.Result.bind_ok read
      cases read
      exact direct (targets bound hit)

theorem relinked {scope : Option FileNames}
    (linked : scope.elim (.ok m) (·.link m calls) = .ok out)
    (member : d ∈ out.declarations.toList) (hit : d.header.words = ["import",lib.name]) :
    ∃ raw ∈ m.declarations.toList, Reference scope lib raw.header.words := by
  cases scope with
  | none => cases linked; exact ⟨d,member,by rw [hit]; exact .direct⟩
  | some _ => exact joined linked member hit

end ViveProofs.CoreSyntax.Linked.Libraries
