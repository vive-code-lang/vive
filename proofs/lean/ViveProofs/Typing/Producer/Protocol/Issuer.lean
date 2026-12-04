-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Protocol.Receipt
import ViveProofs.Typing.Producer.Protocol.Stable
import ViveProofs.Typing.Producer.Headers

/-! A checked program supplies the control bounds, the dispatch validation and the grant solver itself. -/
namespace ViveProofs.Typing.Producer.Protocol

open Vive.Core

open KeyLower

structure Issuer (p : Checked) : Prop where
  issued : ∃ o : Admission.Origin, ∃ raw mode exclusions, o.Produces raw mode exclusions p
  gates : ∀ q ∈ p.procs, Stable p q → Gates q
  check : Capabilities.check p = .ok ()
  unique : (p.procs.map (·.decl.name)).Nodup

theorem Issuer.admitted (run : Vive.Core.check source = .ok p) : Issuer p := by
  obtain ⟨o,issue⟩ := check_bodies run
  exact ⟨⟨o,_,_,_,issue⟩,fun _ mem => safe_gates (check_requirements run) mem,Capabilities.admitted run,check_unique run⟩

theorem Issuer.rechecked {img : ConcreteImage} (run : img.recheck = .ok p) : Issuer p := by
  obtain ⟨o,issue⟩ := img.recheck_bodies run
  exact ⟨⟨o,_,_,_,issue⟩,fun _ mem => safe_gates (img.recheck_requirements run) mem,Capabilities.rechecked run,img.recheck_unique run⟩

theorem Issuer.local_ (h : Issuer p) (mem : q ∈ p.procs) (hi : 0 < q.code.size) : q.LocalBody := by
  obtain ⟨_,_,_,_,src⟩ := h.issued
  have clear := produced_code src mem
  unfold CodeShape at clear
  split at clear
  · rename_i impl
    simpa [Vive.Core.Typing.body,CheckedProc.LocalBody] using impl
  have zero : q.code.size = 0 := by simpa [Array.isEmpty] using clear
  omega

theorem Issuer.sites (h : Issuer p) (mem : q ∈ p.procs) : q.callSites.isOk := by
  apply (CheckedProc.callSites_ok_iff q).mpr
  intro ok pc visited
  obtain ⟨_,_,_,_,src⟩ := h.issued
  have graph := ControlFlow.produced src mem (by simp [ok.1]) ok.2
  cases visited with
  | entry => exact graph.entry
  | edge _ fetch next_ => exact (produced_targets src mem fetch).successors _ next_

theorem Issuer.valid (h : Issuer p) (mem : q ∈ p.procs) (gates : Gates q) : Valid p q := by
  obtain ⟨_,_,_,_,src⟩ := h.issued
  exact ⟨produced_calls src mem,produced_targets src mem,gates⟩

theorem Issuer.direct (h : Issuer p) (safe : Capabilities.scheduled p = false → ∀ q ∈ p.procs, Gates q) : Receipt p := by
  cases on : Capabilities.scheduled p
  · obtain ⟨ns,run⟩ := names (fun _ m => h.sites m)
    exact ⟨ns,run,fun _ m => (h.valid m (safe on _ m)).protocols on m⟩
  obtain ⟨ns,run⟩ := Capabilities.solved h.check on
  refine ⟨ns,run.names,fun _ m => ?_⟩
  obtain ⟨held,_,ok,_⟩ := run.grants m
  exact ⟨held,ok⟩

theorem admitted (run : Vive.Core.check source = .ok p) (ordinary : Admission.Ordinary p) : Receipt p :=
  (Issuer.admitted run).direct (fun _ q mem => (checked_geometry run ordinary q mem).gates)

theorem fromImage {img : ConcreteImage} (run : img.recheck = .ok p) (ordinary : Admission.Ordinary p) : Receipt p :=
  (Issuer.rechecked run).direct (fun _ q mem => (rechecked_geometry run ordinary q mem).gates)

theorem Issuer.stable (h : Issuer p) (mem : q ∈ p.procs) (plain : ∀ {pc : Nat} {n ts args ws y z},
    q.code[pc]? = some (.step (.call n ts args ws) y z) → Plain p n) : Stable p q := by
  obtain ⟨_,_,_,_,issued⟩ := h.issued
  exact fun hit => ⟨produced_calls issued mem hit,plain hit⟩

theorem Issuer.unboundGates (h : Issuer p) (plain : p.methods.Unbound) (mem : q ∈ p.procs) : Gates q :=
  h.gates _ mem (h.stable mem (fun _=>unbound plain _))

theorem Issuer.unbound (h : Issuer p) (plain : p.methods.Unbound) : Receipt p :=
  h.direct (fun _ _ mem => h.unboundGates plain mem)

/-- A source declaration list without method implementations still supports
    generic instances, open methods and joined dispatches. -/
theorem noBindings (run : Vive.Core.check raw = .ok p) (none_ : raw.bindings = []) : Receipt p := by
  apply (Issuer.admitted run).unbound
  obtain ⟨_,ok,rfl⟩ := check_prepared run
  exact Admission.prepared_unbound none_ ok

theorem imageGrants (built : ConcreteImage.build p entry all requestedKeys = .ok img) (run : img.recheck = .ok g) : Receipt g :=
  (Issuer.rechecked run).unbound (img.recheck_unbound built run)

end ViveProofs.Typing.Producer.Protocol
