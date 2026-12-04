-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Receipts

/-!
# Normalization of the declared resource program

The intrinsic result identifies every potential infinite run
with a reached opaque procedure that can itself diverge. A
supplier proof excludes this remaining case, establishing
strong normalization under arbitrary input and host state.
Text-level correspondence transfers the latter to the selected
serial worker with the usual input and native reply premises.
-/
namespace ViveProofs.Ownership.Termination
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical.Owned
open ViveProofs.Expressions.Resources (Meaning Text CompiledDiverges)
open Ownership.Divergence (Busy)

def Normalized (src : Meaning) (name : String) :=
  ∀ {σ} policy (oracle : Provider.Oracle σ) args m h, ¬ src.diverges policy oracle name args m h

def Intrinsic (src : Meaning) (name : String) := Exact.Termination.Settled src.program (fun _ => True) name

variable {src : Meaning} {name : String} {policy : RunPolicy} {oracle : Provider.Oracle σ}

theorem Intrinsic.external (ok : Intrinsic src name) :
    src.diverges policy oracle name args m h ↔
      ∃ events f, Exact.Paths.Walk (Exact.Paths.Move src.program (src.supply policy oracle))
        (Exact.Paths.Focus.start name args m h) events f ∧ Exact.Paths.Outside src.program (Busy src.suppliers policy oracle) f :=
  Exact.Termination.Settled.external ok

theorem normalized (ok : Exact.Termination.Settled src.program (Quiet src.suppliers) name) : Normalized src name :=
  fun _ oracle args mem host => ok _ _ (fun _ proof => proof _ oracle) args mem host

def intrinsic (src : Meaning) (name : String) : Result (PLift (Intrinsic src name)) :=
  Exact.Termination.intrinsic src.program (src.declarations.entries.map Prod.fst) name

/-- Finite local behavior under the actual replies of the supplied procedures. -/
def Relative (src : Meaning) (safe : String → Prop) (name : String) :=
  ∀ {σ} policy (oracle : Provider.Oracle σ) (busy : Exact.Paths.Unbounded σ),
    (∀ n, safe n → ∀ xs m h, ¬ busy n xs m h) → ∀ args mem host,
    ¬ Exact.Paths.Diverges src.program (src.supply policy oracle) busy (Exact.Paths.Focus.start name args mem host)

theorem Relative.normalized (h : Relative src (Quiet src.suppliers) name) : Normalized src name :=
  fun policy oracle => h policy oracle _ (fun _ proof => proof policy oracle)

theorem Relative.external (ok : Relative src safe name) :
    src.diverges policy oracle name args m h ↔
      ∃ events f, Exact.Paths.Walk (Exact.Paths.Move src.program (src.supply policy oracle))
        (Exact.Paths.Focus.start name args m h) events f ∧ Exact.Paths.Outside src.program (Busy src.suppliers policy oracle) f := by
  exact Exact.Termination.external_iff (ok policy oracle (fun _ _ _ _ => False) (by simp) args m h)

def inspect (src : Meaning) (names : Exact.Termination.Names safe) (name : String) : Result (PLift (Relative src safe name)) := do
  let table := reports src pop?
  let ⟨ok⟩ ← Exact.Termination.drains src.program (src.declarations.entries.map Prod.fst) names count (positions table) name
  return ⟨fun _ oracle busy => ok _ busy (approved table oracle)⟩

def client (src : Meaning) := inspect src (safe := fun _ => True) (fun _ => .ok ⟨True.intro⟩)

def check (src : Meaning) (name : String) : Result (PLift (Normalized src name)) := do
  let names := supplied src.suppliers (loops falling)
  let ⟨ok⟩ ← inspect src names name
  return ⟨ok.normalized⟩

theorem Normalized.source (t : Text) (h : t.read name = .ok src) (ok : Normalized src name) :
    ¬ t.diverges policy oracle name args m host := by
  rintro ⟨_,read,inf⟩
  cases Except.ok.inj (read.symm.trans h)
  exact ok _ _ _ _ _ inf

theorem Normalized.deployed (c : ViveProofs.Expressions.Resources.Certificate t input name target)
    (ok : Normalized c.meaning name) (valid : c.accepts args oracle) :
    ¬ CompiledDiverges input target policy oracle args m host :=
  fun inf => ok.source _ c.read ((c.diverges_iff valid).mpr inf)

end ViveProofs.Ownership.Termination
