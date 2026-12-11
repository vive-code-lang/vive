-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Specialization.Built
import ViveProofs.Diagnostics.Signatures.ByteMap
import ViveProofs.Diagnostics.Captured.Targets

/-! Expansion adds private value bindings and emits the ordinary byte-map loop. -/
namespace ViveProofs.Execution.Specialization
open Vive.Core Check Result

open Diagnostics.Signatures (map_opcodes mapOpcodes)
open ValueInputs

def Issuable (d : Proc) := d.floatFamily = false ∧ (d.nativeLeaf.isSome ∨ Grounded d)
def Batch (ds : List Proc) := ∀ d ∈ ds, Issuable d

private theorem unstaged (ok : Issuable d) (run : StagedResults.expand d = .ok out) : out = d := by
  unfold StagedResults.expand at run
  split at run <;> try exact (Except.ok.inj run).symm
  rename_i directive first
  by_cases kw : directive.words == ["stage","results"]
  case neg =>
    simp only [kw,↓reduceIte] at run
    exact (Except.ok.inj run).symm
  simp only [kw,↓reduceIte,pure_bind] at run
  rcases ok.2 with native|ordinary
  · simp only [native,Bool.true_or,↓reduceIte,pure_bind] at run
    contradiction
  have words := ordinary directive (Array.mem_of_getElem? first)
  rw [eq_of_beq kw] at words
  simp [Ground,heads] at words

theorem copied (ok : Issuable d) (run : copyInputs d keys = .ok out) : Issuable out := by
  obtain ⟨⟨copies,init⟩,loop,done⟩ := bind_ok run
  have intro_ := forIn_inv loop (fun v => ∀ r ∈ v.2, Fresh r) (by simp) (by
    rintro name _ ⟨ls,lines⟩ _ before step
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    intro l mem
    rcases Array.mem_push.mp mem with hit|rfl
    · exact before _ hit
    · simp [Fresh,Line.words,Vive.Source.Instruction.words,heads])
  cases done
  refine ⟨ok.1,?_⟩
  rcases ok.2 with native|ordinary
  · exact .inl native
  right
  apply ordinary.lift
  · simp only [layout,List.map_append,←List.append_assoc]
    exact fun _ mem => List.mem_append_left _ mem
  intro l mem
  rcases Array.mem_append.mp mem with new|old
  · exact .inr (intro_ _ new)
  · exact .inl old

theorem recheckInputs (ok : Issuable d) (run : ValueInputs.recheck d = .ok out) : Issuable out := by
  unfold ValueInputs.recheck at run
  split at run
  · rw [unstaged ok run]; exact ok
  obtain ⟨_,first,run⟩ := bind_ok run
  cases unstaged ok first
  repeat' first
    | exact copied ok run
    | cases Except.ok.inj run; exact ok
    | simp only [pure_bind] at run
    | split at run
    | contradiction

private theorem ordinary_map (spec : MapSpec) (d : Proc) :
    Issuable {(spec.elaborate d.name d.origin d.location d.isPrivate) with sourceName := d.sourceName} := by
  refine ⟨?_,.inr ?_⟩
  · unfold MapSpec.elaborate MapSpec.procedure
    simp only [Id.run,pure,bind,Id.instMonad]
    rfl
  intro row mem
  apply Ground.plain
  have disjoint : ∀ s ∈ mapOpcodes, s ∉ heads := by decide
  exact disjoint _ (map_opcodes spec d.name d.origin d.location d.isPrivate mem)

theorem expanded (flags : d.floatFamily = false ∧ Draft d) (run : Admission.expandInput true d = .ok e) : Issuable e := by
  simp only [Admission.expandInput,Admission.initialFrame,↓reduceIte,flags.1,Bool.false_eq_true] at run
  cases h : d.byteMap <;> rw [h] at run
  · apply recheckInputs _ (of_mapError run)
    exact ⟨flags.1,flags.2.imp_right (fun v => v.resolve_left (by simp [h]))⟩
  cases run
  exact ordinary_map _ _

private theorem head_ (same : Diagnostics.Captured.Same ("call" :: xs) ys) : ys.headD "" = "call" := by
  have read := CoreSyntax.Body.statement_plain (ws:=xs) (w:="call") (by decide)
  have mark := same.mark
  have op := same.op
  rw [Diagnostics.Captured.opcode,Diagnostics.Captured.opcode,Diagnostics.Captured.command,Diagnostics.Captured.command,read] at op
  rw [read] at mark
  cases ys with
  | nil => contradiction
  | cons n rest =>
    unfold Vive.Source.statement at op mark
    by_cases label_ : n.endsWith ":"
    · simp [label_] at mark
    simpa [label_] using op

private theorem retargeted (written : Check.Retargeted row) : Fresh row := by
  cases written with
  | @call target args name line called =>
    have same := Diagnostics.Captured.instruction line.content (fun _ => pure name)
    change Diagnostics.Captured.Same line.words (retargetWorker name line).words at same
    rw [called] at same
    simp only [Fresh,head_ same]
    decide

private theorem parallel (src : Batch p.procs) (run : parallelProviders p [] = .ok q) : Batch q.procs := by
  intro dst mem
  obtain ⟨d,base,role⟩ := parallel_origin run dst mem
  obtain ⟨fixed,ok⟩ := src _ base
  cases role with
  | body eq rows =>
    rw [eq]
    refine ⟨fixed,ok.imp_right ?_⟩
    intro live
    refine live.lift (fun _ m => m) ?_
    intro x at_
    obtain same|fresh := rows _ at_
    · exact .inl same
    exact .inr (retargeted fresh)
  | forward _ _ _ _ kind _ _ made =>
    refine ⟨kind,.inr ?_⟩
    intro x where_
    apply Ground.plain
    have found := List.contains_iff_mem.mp (List.all_eq_true.mp made.commands _ (Array.mem_toList.mpr where_))
    have not_ : ∀ s ∈ ["call","return"], s ∉ heads := by decide
    exact not_ _ found

private theorem named (clear : Issuable d) : Issuable {d with name := n} :=
  ⟨clear.1,clear.2.imp_right (fun ready => ready.same rfl rfl)⟩

private theorem published (clear : Issuable src) (change : Admission.Publication s src dst) : Issuable dst := by
  cases change with
  | ordinary _ eq =>
    rw [eq]
    exact ⟨clear.1,clear.2.imp_right (fun ready => ready.same rfl rfl)⟩
  | family kind _ _ _ => rw [clear.1] at kind; contradiction

theorem bound (done : Admission.bindBodies p true {} none = .ok unit) (initial : Seeds p) : Batch unit.source.procs := by
  obtain ⟨t⟩ := Admission.scope_trace done
  have ok : Batch t.expanded := by
    intro q hit
    obtain ⟨d,mem,read⟩ := mapM_produced t.expand hit
    exact expanded ⟨(initial d mem).1,(initial d mem).2.1⟩ read
  have bind_ := t.bind
  rw [t.rechecked.1] at bind_
  have ready := parallel ok t.providers
  intro d hit
  obtain ⟨src,mem,kind⟩ := t.owned hit
  apply published _ kind
  rw [(ProcedureScope.bind_lexical bind_).ordered] at mem
  obtain ⟨v,h,rfl⟩ := List.mem_map.mp mem
  rw [ProcedureScope.installed_shape bind_ h]
  exact named (ready v h)

end ViveProofs.Execution.Specialization
