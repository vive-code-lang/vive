-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Progress

/-! Public observations of a lexical invocation. A query describes
    the prepared arguments and world at any point before an external
    response. Blocking and divergence both describe possible paths
    under the same arbitrary stateful oracle. -/
namespace ViveProofs.Expressions.Protocol
open Vive.Core Reference Vive.Compiler.Correspondence
open Lexical (Packet resultWidth)
open Lexical.Borrowed (Actuals callArgs)
open Lexical.SmallStep.Requested (Watcher intercept Pending)
open Region.Reference (World)

inductive Observation (σ : Type) where
  | result (value : Option Packet) (final : World σ)
  | request (leaf : NativeLeaf) (actual : Slots) (before : World σ)
  | fault (message : String) (final : World σ)
  | blocked
  | diverges

def atRequest (key : NativeLeaf) (args : Slots) (now : World σ) : Watcher σ :=
  fun k vs w => k = key ∧ vs = args ∧ w = now

def lexical {oracle : Provider.Oracle σ} {enabled : Bool} (p : Lexical.Borrowed.Program (.host enabled oracle arbiter))
    (name : String) (xs : Actuals) (w : World σ) : Observation σ → Prop
  | .result v z => Lexical.SmallStep.Returns p name xs w v z
  | .request leaf args s => Lexical.SmallStep.Intent.seeks p (intercept arbiter (atRequest leaf args s)) name xs w
  | .fault .. => False
  | .blocked => Lexical.SmallStep.Blocks p name xs w
  | .diverges => Lexical.SmallStep.Diverges p name xs w

def reference (g : Checked) (q : CheckedProc) (format : Lexical.Encoding) (policy : RunPolicy)
    (oracle : Provider.Oracle σ) (xs : Actuals) (w : World σ) : Observation σ → Prop
  | .result v z => Lexical.Borrowed.executes g q policy oracle xs w v z format
  | .request leaf args s => Pending g policy oracle (atRequest leaf args s) q (callArgs xs (resultWidth q)) w.1 w.2
  | .fault message z => Provider.Execution g policy oracle (Lexical.Borrowed.start q xs (resultWidth q)) [] w.1 w.2 (.fault message) z.1 z.2
  | .blocked => ViveProofs.Divergence.CanBlock g policy oracle (Lexical.Borrowed.start q xs (resultWidth q)) [] w.1 w.2
  | .diverges => ViveProofs.Divergence.Diverges g policy oracle (Progress.entry q xs w.1 w.2)

theorem selected {oracle : Provider.Oracle σ} (c : Lexical.Borrowed.Certificate p g name target denials enabled nominal format arbiter)
    (input : Lexical.SmallStep.Inputs c xs) (native : Lexical.Launch.supplies g arbiter (enabled → Lexical.HostFrame.conforms g oracle)) :
    lexical ((p.serial policy denials).on (.host enabled oracle arbiter)) name xs w obs ↔
      reference g c.entry.proc format policy oracle xs w obs := by
  cases obs with
  | result val z =>
    exact Lexical.SmallStep.returns_iff.trans ((c.entry.serial policy).allowed_iff (c.closed.serial policy) native rfl input.fits)
  | request => exact Lexical.SmallStep.Requested.prefix_iff c input native
  | fault msg final =>
    constructor
    · exact False.elim
    · intro h
      change Provider.Execution g policy oracle (Lexical.Borrowed.start c.entry.proc xs (resultWidth c.entry.proc)) [] w.1 w.2 (.fault msg) final.1 final.2 at h
      rw [c.entry.valid.abi.width] at h
      obtain ⟨_,_,_,bad,_⟩ := (c.entry.serial policy).host_backward (c.closed.serial policy) native rfl input.fits input.1 h
      cases bad
  | blocked => exact Progress.blocks_iff c input native
  | diverges => exact Progress.may_iff c input native

theorem relink {oracle : Provider.Oracle σ} (c : Lexical.Borrowed.Certificate p g name target denials false nominal format)
    (input : Lexical.SmallStep.Inputs c xs) (retained : Progress.Extends g q) :
    reference g c.entry.proc format policy oracle xs w obs ↔ reference q c.entry.proc format policy oracle xs w obs := by
  let other := Progress.transfer c retained
  have h : Lexical.SmallStep.Inputs other xs := input
  exact (selected c input (by simp [Lexical.Launch.supplies])).symm.trans (selected other h (by simp [Lexical.Launch.supplies]))

def source (src : Result Lexical.Borrowed.Program) (name : String) (enabled : Bool) (policy : RunPolicy)
    (oracle : Provider.Oracle σ) (xs : Actuals) (w : World σ) (obs : Observation σ) :=
  ∃ p, src = .ok p ∧ lexical ((p.serial policy).on (.host enabled oracle)) name xs w obs

def deployed (built : Result Checked) (target : String) (format : Lexical.Encoding) (policy : RunPolicy)
    (oracle : Provider.Oracle σ) (xs : Actuals) (w : World σ) (obs : Observation σ) :=
  ∃ input g names worker, built = .ok input ∧ input.prepareRoots target = .ok (g,names) ∧
    g.findProc? target = some worker ∧ reference g worker format policy oracle xs w obs

variable {α : Type} {meaning : α → Lexical.Borrowed.Program} {src : Result α} {enabled nominal : Bool}
    {oracle : Provider.Oracle σ} {fmt : α → Lexical.Encoding}

theorem compiled_iff (c : Views.Translation meaning src built name target enabled nominal fmt)
    (input : Execution.Accepted (src.map meaning) name xs nominal) (host : enabled → Lexical.HostFrame.conforms c.graph oracle) :
    source (src.map meaning) name enabled policy oracle xs w obs ↔ deployed built target (fmt c.front) policy oracle xs w obs := by
  simp [-Checked.findProc?_eq,source,deployed,c.original,c.built,c.selected,c.lexical.selected]
  exact selected c.lexical ((Execution.accepted_iff c).mp input) host

theorem same (a : Views.Translation meaning src left name first enabled nominal fmt)
    (b : Views.Translation meaning src right name second enabled nominal fmt)
    (input : Execution.Accepted (src.map meaning) name xs nominal)
    (one : enabled → Lexical.HostFrame.conforms a.graph oracle) (two : enabled → Lexical.HostFrame.conforms b.graph oracle) :
    deployed left first (fmt a.front) policy oracle xs w obs ↔ deployed right second (fmt b.front) policy oracle xs w obs :=
  (compiled_iff a input one).symm.trans (compiled_iff b input two)

end ViveProofs.Expressions.Protocol
