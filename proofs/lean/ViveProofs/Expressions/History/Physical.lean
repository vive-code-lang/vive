-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.History.Process
import ViveProofs.Divergence.Serial

/-! The Reference receipt for a completed native call contains its
    prepared arguments after window formation. Ordinary machine
    steps leave the host state untouched. -/
namespace ViveProofs.Expressions.History
open Vive.Core Reference Vive.Compiler.Correspondence
open Progress (Tape count bump Allowed Records)
open Vive.Analysis (Infinite)

namespace Physical
open ViveProofs.Divergence (Configuration Continues Diverges)

abbrev State := Configuration Unit

def body (v : Configuration σ) : State := ⟨v.frame,v.stack,v.memory,()⟩
def resume (v : State) (host : σ) : Configuration σ := ⟨v.frame,v.stack,v.memory,host⟩

def rule (p : Checked) (policy : RunPolicy) : Rule State :=
  fun _ o x a y b => Continues p policy o (resume x a) (resume y b)

private theorem emits (h : Provider.Step p policy o f ks mem s out t) :
    ∃ e, provided o s e t ∧ ∀ {σ} (oracle : Provider.Oracle σ) a b, provided oracle a e b → Provider.Step p policy oracle f ks mem a out b := by
  cases h with
  | ordinary go => exact ⟨none,rfl,fun oracle _ _ h => by cases h; exact .ordinary go⟩
  | foreign call =>
    cases call with
    | dispatch site prep found foreign given =>
      exact ⟨some ⟨_,_,_,_⟩,given,fun _ _ _ valid => .foreign (.dispatch site prep found foreign valid)⟩

def process (p : Checked) (policy : RunPolicy) : Process State where
  rule := rule p policy
  factors := by intro σ o x a y b t; exact emits (o := o) t
  unique := by
    rintro _ o ok _ ⟨⟨_,_,_,_⟩,_⟩ ⟨⟨_,_,_,_⟩,_⟩ a b
    obtain ⟨e,t⟩ := (Provider.Step.comparison a b).resolve_right (fun h => h.disagrees ok)
    cases e; cases t; rfl

variable {o : Provider.Oracle σ} {v : Configuration σ}

theorem diverges : (process p policy).diverges o (body v) v.host ↔ Diverges p policy o v := by
  constructor
  · rintro ⟨s,h,steps⟩
    exact ⟨fun i => resume (s i).1 (s i).2,by simp only [h]; rfl,steps⟩
  · rintro ⟨s,h,steps⟩
    exact ⟨fun i => (body (s i),(s i).host),by simp only [h],steps⟩

def history (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (v : Configuration σ) (tape : Journal σ) :=
  (process p policy).history oracle (body v) v.host tape

theorem all : Diverges p policy o v ↔ ∃ t, history p policy o v t :=
  diverges.symm.trans (process p policy).observed

def marked (v : Configuration σ) : Configuration (σ × Nat) := resume (body v) (v.host,0)

theorem precise : history p policy o v tape ↔ Minimal (fun t => Diverges p policy (replay o t) (marked v)) tape :=
  (process p policy).precise.trans (Minimal.transfer fun _ => diverges (v := marked v))

end Physical

end ViveProofs.Expressions.History
