-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Resources.Translation
import ViveProofs.Ownership.Divergence
import ViveProofs.Divergence
import ViveProofs.Divergence.Linking

/-! Source resource invocations descend through the declared lexical
    helpers. A diverging opaque call is supplied by the corresponding
    framed procedure reconstructed from the source documents. The
    selected deployment has exactly the same possible divergence. -/
namespace ViveProofs.Expressions.Resources
open Vive.Core Vive.Compiler.Correspondence

open Reference
open FrameOccupancy.Composition (Inputs)
open ViveProofs.Ownership.Divergence (Busy Possible family_iff)
open ViveProofs.Divergence (Diverges aligned_iff linked_iff)
variable {oracle : Provider.Oracle σ}

private theorem staysBusy (pair : Coupled p q) (h : Busy p policy oracle n args m host) : Busy q policy oracle n args m host := by
  obtain ⟨a,found,internal,inf⟩ := h
  have hit : p.findProc? n = some a := by simpa using Provider.resolved found
  obtain ⟨b,chosen,same,⟨left⟩⟩ := pair.1 hit
  obtain ⟨_,_,_,⟨right⟩⟩ := pair.2 chosen
  have plain : (q.findProc? n).any (·.decl.nativeLeaf.isNone) = true := by
    rw [chosen]
    simpa [←same] using internal
  exact ⟨b,by rw [Machine.findProc,chosen],same ▸ internal,(aligned_iff left right plain hit chosen).mp inf⟩

theorem Coupled.busy (pair : Coupled p q) (policy : RunPolicy) (oracle : Provider.Oracle σ) :
    Busy p policy oracle = Busy q policy oracle := by
  funext name args mem host
  exact propext ⟨staysBusy pair,staysBusy ⟨pair.2,pair.1⟩⟩

def Meaning.diverges (m : Meaning) := @Possible σ m.program m.suppliers

def Text.diverges (t : Text) (policy : RunPolicy) (oracle : Provider.Oracle σ) (root : String) (args : Slots) (m : Memory) (h : σ) :=
  ∃ src, t.read root = .ok src ∧ src.diverges policy oracle root args m h

def CompiledDiverges (compiled : Result Checked) (target : String) (policy : RunPolicy)
    (oracle : Provider.Oracle σ) (args : Slots) (m : Memory) (h : σ) :=
  ∃ input g names q, compiled = .ok input ∧ input.prepareRoots target = .ok (g,names) ∧
    g.findProc? target = some q ∧ Diverges g policy oracle ⟨Machine.frame q args,[],m,h⟩

theorem Verified.diverges_iff (c : Verified src g name target) (inputs : Inputs g.records c.worker.decl args)
    (supplies : Provider.Supplies g oracle (Typed.Reply g.records)) :
    src.diverges policy oracle name args m h ↔ Diverges g policy oracle ⟨Machine.frame c.worker args,[],m,h⟩ := by
  let ctx := c.session policy inputs supplies m h
  calc
    _ ↔ Possible src.program c.labels.workers policy oracle name args m h := by
      unfold Meaning.diverges Possible
      rw [c.providers _ policy oracle,c.coupled.busy policy oracle]
    _ ↔ Diverges c.labels.workers policy oracle ⟨Machine.frame c.lexical args,[],m,h⟩ :=
      family_iff c.family ctx (src.program.value c.included)
    _ ↔ _ := linked_iff c.link c.entry c.deployed

theorem Certificate.diverges_iff (c : Certificate t input name target) (valid : c.accepts args oracle) :
    t.diverges policy oracle name args m h ↔ CompiledDiverges input target policy oracle args m h := by
  simp [-Checked.findProc?_eq,Text.diverges,c.read,CompiledDiverges,c.built,c.selected,c.verified.selected]
  exact c.verified.diverges_iff valid.1 valid.2

theorem Certificate.same_divergence (a : Certificate t input name target) (b : Certificate t other name dest)
    (left : a.accepts args oracle) (right : b.accepts args oracle) :
    CompiledDiverges input target policy oracle args m h ↔ CompiledDiverges other dest policy oracle args m h :=
  (a.diverges_iff left).symm.trans (b.diverges_iff right)

end ViveProofs.Expressions.Resources
