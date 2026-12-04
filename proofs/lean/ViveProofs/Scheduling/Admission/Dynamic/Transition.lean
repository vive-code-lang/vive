-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Source
import ViveProofs.Scheduling.Admission.Dynamic.Ordinary
import Vive.Core.Reference.Provider.Determinism

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Machine (Frame Continuation Next)
open Provider (Step Functional)

def mode (policy : RunPolicy) (f : Frame) (b : Bits) :=
  if request f then {policy with admitParallel := policy.admitParallel && b 0} else policy

def Transition (p : Checked) (policy : RunPolicy) (f : Frame) (ks : List Continuation)
    (m : Memory) (b : Bits) (u : Next) (r : Bits) :=
  Machine.advance p (mode policy f b) f ks m = .ok u ∧ r = b.next (request f)

theorem functional : Functional (oracle policy) := by
  intro leaf args m h a b u v one two
  cases leaf <;> try contradiction
  exact Prod.mk.inj (Option.some.inj (one.symm.trans two))

variable {p : Checked} {f : Frame}

theorem gate (yes : request f) : ∃ y n, f.proc.code[f.pc]? = some (.step .joinStart y n) ∧ f.proc.decl.body[f.pc]!.totalFork = false := by
  obtain ⟨hit,flag⟩ := Bool.and_eq_true_iff.mp yes
  have no : f.proc.decl.body[f.pc]!.totalFork = false := by simpa using flag
  split at hit
  · exact ⟨_,_,by assumption,no⟩
  · contradiction

namespace Virtual

def Issued (p : Checked) (policy : RunPolicy) (f : Frame) (ks : List Continuation) (m : Memory) (b : Bits) :=
  Step (graph p) policy (oracle policy) ((map p).frame f) ((map p).stack ks) m b

private theorem forced (on : request f) :
    ∃ u, Transition p policy f ks m b u b.tail ∧ Issued p policy f ks m b ((map p).next u) b.tail := by
  obtain ⟨y,n,site,no⟩ := gate on
  let choice := policy.admitParallel && b 0
  let next := Next.next {f with pc := if choice then y else n} ks m
  have move : Transition p policy f ks m b next b.tail := by
    unfold Transition
    simp [mode,on,Machine.advance,site,runOp,next,choice,Bits.next,bind,Except.bind,pure,Except.pure]
  refine ⟨next,move,?_⟩
  let frame := (map p).frame f
  have pc : frame.proc.code[frame.pc]? = some (.step (.call (symbol p) [] [] []) y n) := by
    change (copy (symbol p) f.proc).code[f.pc]? = _
    rw [copied,site,no]; rfl
  have prep : prepareCall frame.slots [] [] = .ok (some (#[],[])) := rfl
  have native : (service (symbol p)).decl.nativeLeaf = some (.external (symbol p)) := rfl
  have reply : oracle policy (.external (symbol p)) #[] m b ⟨choice,#[],m⟩ b.tail := rfl
  exact .foreign (.dispatch pc prep (active p) native reply)

theorem forward (found : f.proc ∈ p.procs) (go : Transition p policy f ks m b u r) :
    Issued p policy f ks m b ((map p).next u) r := by
  cases h : request f
  · simp only [Transition,mode,h,Bool.false_eq_true,↓reduceIte,Bits.next] at go
    obtain ⟨ran,rfl⟩ := go
    exact .ordinary (by rw [advance found h,ran]; rfl)
  · obtain ⟨v,move,step⟩ := forced (p := p) (policy := policy) (m := m) (b := b) (ks := ks) h
    rw [Except.ok.inj (go.1.symm.trans move.1),go.2.trans move.2.symm]
    exact step

theorem backward (closed : p.procs.all (·.decl.nativeLeaf.isNone)) (found : f.proc ∈ p.procs)
    (take_ : Issued p policy f ks m b u r) :
    ∃ v, Transition p policy f ks m b v r ∧ (map p).next v = u := by
  cases h : request f
  · cases take_ with
    | foreign ask => exact (plain closed found h ask).elim
    | ordinary act =>
      rw [advance found h] at act
      cases go : Machine.advance p policy f ks m <;> rw [go] at act
      · contradiction
      exact ⟨_,⟨by simpa [mode,h] using go,by simp [h,Bits.next]⟩,Except.ok.inj act⟩
  · obtain ⟨v,move,step⟩ := forced (p := p) (policy := policy) (m := m) (b := b) (ks := ks) h
    rcases Step.comparison step take_ with ⟨same,rfl⟩ | clash
    · exact ⟨v,move,same⟩
    · exact (clash.disagrees functional).elim

end Virtual

end ViveProofs.Scheduling.Admission.Dynamic
