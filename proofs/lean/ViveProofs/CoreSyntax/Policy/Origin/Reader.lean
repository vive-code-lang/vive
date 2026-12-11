-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Check
import ViveProofs.CoreSyntax.Header.Clauses
import ViveProofs.CoreSyntax.Policy.Origin.Matches

/-! Run the normal compiler on a module list or a captured set
    of files, retaining the typed frontend output for comparison.
    This reader succeeds exactly when the actual compiler succeeds
    and its workers preserve the ordered restrictions. -/
namespace ViveProofs.CoreSyntax.Policy.Origin
open Vive.Core (Program Checked Result)
open Vive.Source (Module Files)
open Vive.Frontend (declarations)

def Correspondence (ms : List Module) (g : Checked) :=
  ∀ ds, declarations ms = .ok ds → Complete ds.program g

private def accept (inputs : Program) (graph : Checked) : Result Checked :=
  if coherent inputs graph then .ok graph else .error "limited call correspondence failed"

private theorem accept_iff : accept src g = .ok h ↔ g = h ∧ Complete src h := by
  unfold accept
  cases passed : coherent src g
  · simp
    rintro rfl
    simp [←coherent_iff,passed]
  · simp only [↓reduceIte,Except.ok.injEq]
    exact ⟨fun e => ⟨e,e ▸ coherent_iff.mp passed⟩,And.left⟩

def inspect (ms : List Module) (configure : Program → Result Program := pure) : Result Checked := do
  let src := (← declarations ms).program
  let g ← Vive.Core.check (← configure src)
  accept src g

theorem inspect_iff : inspect ms cfg = .ok g ↔ Vive.Compiler.check ms cfg = .ok g ∧ Correspondence ms g := by
  unfold inspect Vive.Compiler.check
  simp only [Header.bind_iff,accept_iff]
  constructor
  · rintro ⟨ds,h,p,c,_,k,rfl,pair⟩
    exact ⟨⟨ds,h,p,c,k⟩,by intro out e; cases Except.ok.inj (h.symm.trans e); exact pair⟩
  · rintro ⟨⟨ds,h,p,c,k⟩,pair⟩
    exact ⟨ds,h,p,c,g,k,rfl,pair ds h⟩

def fromFiles (files : Files) (cfg : Program → Result Program := pure) : Result Checked := do
  inspect (← files.modules) cfg

def Linked (files : Files) (g : Checked) := ∀ ms, files.modules = .ok ms → Correspondence ms g

theorem fromFiles_iff : fromFiles files cfg = .ok g ↔ Vive.Compiler.fromFiles files cfg = .ok g ∧ Linked files g := by
  unfold fromFiles Vive.Compiler.fromFiles
  simp only [Header.bind_iff,inspect_iff]
  constructor
  · rintro ⟨ms,h,compiled,pair⟩
    exact ⟨⟨ms,h,compiled⟩,by intro out e; cases Except.ok.inj (h.symm.trans e); exact pair⟩
  · rintro ⟨⟨ms,h,compiled⟩,pair⟩
    exact ⟨ms,h,compiled,pair ms h⟩

def fromSource (text : String) : Result Checked := do
  inspect [← Vive.Source.parse text]

theorem fromSource_iff : fromSource text = .ok g ↔ Vive.Compiler.fromSource text = .ok g ∧
    (∀ m, Vive.Source.parse text = .ok m → Correspondence [m] g) := by
  unfold fromSource Vive.Compiler.fromSource
  simp only [Header.bind_iff,inspect_iff]
  constructor
  · rintro ⟨m,h,compiled,pair⟩
    exact ⟨⟨m,h,compiled⟩,by intro out e; cases Except.ok.inj (h.symm.trans e); exact pair⟩
  · rintro ⟨⟨m,h,compiled⟩,pair⟩
    exact ⟨m,h,compiled,pair m h⟩

end ViveProofs.CoreSyntax.Policy.Origin
