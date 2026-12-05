-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Parser.Capture

/-! A diamond reuses the completed shared file under two qualifiers.
    An import back to a still-active file closes a cycle. -/
open Vive.Surface ViveProofs.Parser.Capture

run_cmd
  let files := #[("entry.vive","main"),("left.vive","l"),("right.vive","r"),("util/shared.vive","s")]
  let capture : ModuleCapture := ⟨"entry.vive",files⟩
  let docs : Documents := .ofList [
    ("main","module root; import left; import right;"),
    ("l","module left; import util.shared as a;"),
    ("r","module right; import util.shared as b;"),
    ("s","module util.shared;")]
  let graph ← IO.ofExcept (ModuleGraph.restore capture docs)
  unless graph.modules.map (·.path) == #["main","l","s","r"] do throwError "incorrect publication order"
  unless graph.logicalFiles.map (·.2) == #["main","l","s","r","s"] do throwError "missing import site"
  let replay ← IO.ofExcept (ModuleGraph.restore graph.capture (documents graph))
  unless replay.logicalFiles == graph.logicalFiles do throwError "recapture changed the visited files"
  let .error cycle := ModuleGraph.restore capture (docs.insert "s" "module util.shared; import left;")
    | throwError "reopened active file"
  unless cycle.endsWith "cyclic module imports are not supported" do throwError "{cycle}"
  let .error absent := ModuleGraph.restore capture (docs.erase "s") | throwError "replayed missing document"
  unless absent.endsWith "missing captured source for util/shared.vive" do throwError "{absent}"

run_cmd
  let .error missing := Frame.Logical.header "case" none 7 "fn" (qualifier := "pkg_")
    | throwError "accepted a missing procedure name"
  unless missing == "case:7:3: S_SYNTAX: expected an operand" do throwError "{missing}"
  let .error signature := Frame.Logical.signature "case" 4 "" {} {}
    | throwError "accepted a missing signature name"
  unless signature == "case:4:1: S_SIGNATURE: expected a named procedure signature" do throwError "{signature}"
