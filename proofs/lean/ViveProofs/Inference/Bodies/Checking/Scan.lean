-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Checking.Replacement
import ViveProofs.Inference.Bodies.Blocks.Sequence
import ViveProofs.Inference.Discovery.Module

/-! Scanning the ordinary statements can allocate new anchors
    from Boolean operations and from local annotations.
    Each of those types belongs to the ordinary profile. -/
namespace ViveProofs.Inference.Bodies.Checking
open Vive.Surface Vive.Surface.Elaboration Unification

open Discovery (Language)
open PrivateInputs (Snapshot)

def Scans (lang : Language) (m : PrivateInputs.Discover old α) := Keeps (Ordinary lang.calls.env) lang m

private theorem each {xs : Array Stmt} (s : ∀ a ∈ xs, Scans lang (Discovery.next (old := old) out a)) :
    Scans lang (PrivateInputs.scan (old := old) xs out) := by
  rw [Discovery.scan_sequence]
  exact Keeps.sequence fun a h => s a (Array.mem_toList.mp h)

theorem step {lang : Language} (s : Blocks.Form allowed lang.calls.env a) (heads : ∀ n, allowed n → SupportedHead (Ordinary lang.calls.env) lang n)
    (boolean_ : Ordinary lang.calls.env boolTy) (out : Var) : Scans lang (Discovery.next (old := old) out a) := by
  induction s with
  | ret val => exact Keeps.discard (probe_range val heads boolean_ (some out) false)
  | binding val note =>
    exact Keeps.bind (Keeps.annotation note) fun hint =>
      Keeps.bind (probe_range val heads boolean_ hint false) fun v => Keeps.local_ _ v
  | assignment _ v => exact replacing (probe_range v heads boolean_) _
  | transfer => exact Keeps.pure _
  | branch term _ _ y n =>
    have use_ := probe_range (old := old) term heads boolean_
    have left := each y
    have right := each n
    unfold Scans at *
    unfold Probes at use_
    change Ordinary lang.calls.env (.named "Bool") at boolean_
    simp only [Discovery.next,PrivateInputs.scanStatement]
    probe_inside
  | loop term _ go =>
    have use_ := probe_range (old := old) term heads boolean_
    have body := each go
    unfold Scans at *
    unfold Probes at use_
    change Ordinary lang.calls.env (.named "Bool") at boolean_
    simp only [Discovery.next,PrivateInputs.scanStatement]
    probe_inside
  | count term _ go =>
    have use_ := probe_range (old := old) term heads boolean_
    have body := each go
    unfold Scans at *
    unfold Probes at use_
    simp only [Discovery.next,PrivateInputs.scanStatement]
    probe_inside

theorem scan {lang : Language} (s : Blocks.Forms allowed lang.calls.env xs) (heads : ∀ n, allowed n → SupportedHead (Ordinary lang.calls.env) lang n)
    (boolean_ : Ordinary lang.calls.env boolTy) : Scans lang (PrivateInputs.scan (old := old) xs out) :=
  each fun a mem => step (s a mem) heads boolean_ out

theorem install (f : Signature) : Keeps p lang (PrivateInputs.parameters (old := old) f) := by
  rw [Discovery.loadFormals]
  exact Keeps.sequence fun x _ => Keeps.local_ x.1 x.2.1

def ReadsForms (lang : Language) (ds : Array Decl) :=
  ∀ d ∈ ds, ∀ xs f, Discovery.participant lang d = some (xs,f) → ∀ old, Scans lang (PrivateInputs.scan (old := old) xs f.result)

theorem visit (forms : ReadsForms lang ds) (i : Nat) : Scans lang (PrivateInputs.visit (old := old) ds i) := by
  intro q state
  rw [Discovery.visit_cases,state.language]
  by_cases lt : i < ds.size
  · rw [getElem!_pos ds i lt]
    cases body : Discovery.participant lang ds[i] with
    | none => exact state
    | some pair =>
      obtain ⟨xs,f⟩ := pair
      exact forms _ (Array.getElem_mem lt) _ _ body _ _ (install f _ state)
  · rw [getElem!_neg ds i lt]; exact state

end ViveProofs.Inference.Bodies.Checking
