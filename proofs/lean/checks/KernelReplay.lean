-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveAudit

/-! A theorem in one module uses a forged definition in an import.
    The stored terms name no axioms. Replaying their dependency must
    detect that True.intro has the wrong type. -/
open Lean Elab Command

private def appended (s : ImportState) (name : Name) (decl : ConstantInfo) : ImportState :=
  let data : ModuleData := {
    imports := #[{module := s.moduleNames.back!}]
    constants := #[decl], constNames := #[decl.name], extraConstNames := #[], entries := #[] }
  {s with moduleNames := s.moduleNames.push name, moduleData := s.moduleData.push data}

run_cmd
  let imports := #[{module := `Init.Prelude : Import}]
  let (_,s) ← (importModulesCore imports).run
  let bad := ConstantInfo.defnInfo {
    name := `Dependency.witness, type := mkConst `False, levelParams := []
    value := mkConst `True.intro, hints := .abbrev, safety := .safe }
  let result := ConstantInfo.thmInfo {
    name := `Vive.Probe.result, type := bad.type, levelParams := []
    value := mkConst bad.name }
  let s := appended (appended s `Dependency bad) `Vive.Probe result
  let env ← finalizeImport s imports {} 0 false false
  let (_,found) := ((CollectAxioms.collect result.name).run env).run {}
  unless found.axioms.isEmpty do throwError "the input should have no axioms"
  match ← (ViveAudit.inspect env .core).toBaseIO with
  | .error err =>
    unless err.toString.startsWith s!"(kernel) declaration type mismatch, '{bad.name}'" do
      throwError "unexpected audit error: {err.toString}"
  | .ok _ => throwError "kernel replay accepted a malformed imported definition"
