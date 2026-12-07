-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Preparation.Bodies
import ViveProofs.Packages.Preparation.Hosts
import ViveProofs.Packages.Preparation.Names
import ViveProofs.Packages.Preparation.Calls
import ViveProofs.Packages.Receipts

/-! VC-012/017. The request may proceed to recipe construction
    exactly when it selects authorized workers and every selected
    host has a source binding and an admissible call region. -/
namespace ViveProofs.Packages.Preparation
open Vive.Core Vive.Compiler.Package
open ViveProofs.Typing.Producer
open NativeWorkers (Basis)

theorem prepare (lib : Templates.Library) (ready : Basis p (rootsFor sel es) trust save w g prov)
    (h : Grant w es sel) :
    ∃ r, Placement.prepare p es trust sums obj save mode sel separate shareRows = .ok r ∧ r.workers = w :=
  Reselection.place (basis ready) (workers lib ready) ((grant ready).mpr h)

def Eligible (p : Checked) (es : List Export) (trust : List String) (saved : Std.HashSet String) (sel : Option Selection) :=
  ∃ w g prov, Basis p (rootsFor sel es) trust saved w g prov ∧ Grant w es sel

theorem placement (lib : Templates.Library) :
    (∃ r, Placement.prepare p es trust sums obj save mode sel separate shareRows = .ok r) ↔ Eligible p es trust save sel := by
  constructor
  · rintro ⟨r,ok⟩
    have d := Layout.derived ok
    obtain ⟨_,_,b⟩ := d.sources
    exact ⟨_,_,_,b,(grant b).mp d.hosts⟩
  · rintro ⟨_,_,_,b,permits⟩
    obtain ⟨_,ready,_⟩ := prepare lib b permits (sums := sums) (obj := obj) (mode := mode)
    exact ⟨_,ready⟩

/-- Import summaries, object callees and closed-build mode guide
    placement independently of whether the request is admissible. -/
theorem inputs (lib : Templates.Library) :
    (∃ r, Placement.prepare p es trust sums obj save mode sel separate shareRows = .ok r) ↔
      ∃ r, Placement.prepare p es trust hints calls_ save isolated sel separate shareRows = .ok r := by
  rw [placement lib,placement lib]

def Accepted (req : LinkRequest) (images : List Vive.Compiler.Package.Unit) :=
  ∃ p, link images = .ok p ∧ Eligible p req.exports req.trusted (.ofList req.archiveWorkers) req.selection

theorem preflight (lib : Templates.Library) (req : LinkRequest) (images : List Vive.Compiler.Package.Unit) :
    (∃ r, Receipts.before req images = .ok r) ↔ Accepted req images := by
  constructor
  · rintro ⟨r,prep⟩
    obtain ⟨_,merged,ok⟩ := Result.bind_ok prep
    exact ⟨_,merged,(placement lib).mp ⟨r,ok⟩⟩
  · rintro ⟨p,merged,eligible⟩
    unfold Receipts.before
    rw [merged]
    exact (placement lib).mpr eligible

def Law := ∀ req units, (∃ r, Receipts.before req units = .ok r) ↔ Accepted req units

/-- Check the embedded key declarations once to obtain the placement
    law for every package request, including future source inputs. -/
def certify : Result (PLift Law) := Templates.read.map fun h => ⟨preflight h.down⟩

end ViveProofs.Packages.Preparation
