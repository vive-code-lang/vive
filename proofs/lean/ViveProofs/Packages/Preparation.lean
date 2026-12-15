-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Preparation.Bodies
import ViveProofs.Packages.Preparation.Hosts
import ViveProofs.Packages.Receipts

/-! VC-012/017. The request may proceed to recipe construction
    exactly when it selects authorized workers and every selected
    host has a source binding and an admissible call region. -/
namespace ViveProofs.Packages.Preparation
open Vive.Core Vive.Compiler.Package
open ViveProofs.Typing.Producer
open NativeWorkers (Basis)

theorem prepare (ready : Basis p (rootsFor sel es) trust save w g prov)
    (h : Grant w es sel) :
    ∃ r, Placement.prepare p es trust ⟨o,obj,save,mode,sel⟩ = .ok r ∧ r.workers = w :=
  Reselection.place (basis ready) (workers ready) ((grant ready).mpr h)

def Eligible (p : Checked) (es : List Export) (trust : List String) (saved : Std.HashSet String) (sel : Option Selection) :=
  ∃ w g prov, Basis p (rootsFor sel es) trust saved w g prov ∧ Grant w es sel

theorem placement :
    (∃ r, Placement.prepare p es trust ⟨o,obj,save,mode,sel⟩ = .ok r) ↔ Eligible p es trust save sel := by
  constructor
  · rintro ⟨r,ok⟩
    have d := Layout.derived ok
    obtain ⟨_,_,b⟩ := d.sources
    exact ⟨_,_,_,b,(grant b).mp d.hosts⟩
  · rintro ⟨_,_,_,b,permits⟩
    obtain ⟨_,ready,_⟩ := prepare b permits (o := o) (obj := obj) (mode := mode)
    exact ⟨_,ready⟩

/-- Import summaries, object callees and closed-build mode guide
    placement independently of whether the request is admissible. -/
theorem inputs :
    (∃ r, Placement.prepare p es trust ⟨o,obj,save,mode,sel⟩ = .ok r) ↔
      ∃ r, Placement.prepare p es trust ⟨other,calls_,save,isolated,sel⟩ = .ok r := by
  rw [placement,placement]

def Accepted (req : LinkRequest) (images : List Vive.Compiler.Package.Unit) :=
  ∃ p, link images = .ok p ∧ Eligible p req.exports req.trusted (.ofList req.archiveWorkers) req.selection

theorem preflight (req : LinkRequest) (images : List Vive.Compiler.Package.Unit) :
    (∃ r, Receipts.before req images = .ok r) ↔ Accepted req images := by
  constructor
  · rintro ⟨r,prep⟩
    obtain ⟨_,merged,ok⟩ := Result.bind_ok prep
    exact ⟨_,merged,(placement).mp ⟨r,ok⟩⟩
  · rintro ⟨p,merged,eligible⟩
    unfold Receipts.before
    rw [merged]
    exact (placement).mpr eligible

def Law := ∀ req units, (∃ r, Receipts.before req units = .ok r) ↔ Accepted req units

end ViveProofs.Packages.Preparation
