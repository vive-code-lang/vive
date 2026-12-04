-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Markers

/-! A probe observes a source request, its selected physical
    invocation, or a stranded physical site before dispatch. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace SmallStep
open Core Reference
open Region.Reference (World depth)

structure Probe (σ : Type) where
  wanted : Interest (World σ) := fun _ _ _ => False
  raised : SignalSet σ := fun _ _ _ => False
  defect : Defect σ := fun _ _ => False

def Probe.focus (p : Probe σ) : Focus (World σ) (Region.Reference.State σ) :=
  ⟨p.wanted,flagged p.raised p.defect⟩

def Probe.gate (p : Probe σ) (arbiter : Option String) (w : World σ) := ∃ n ∈ arbiter, p.raised n #[] w

theorem Probe.tested (p : Probe σ) (c : f.proc.code[f.pc]? = some (.step (.call n ts regs ws) y z))
    (v : prepareCall f.slots regs ws = .ok (some (values,parents))) :
    p.focus.location (.next f [] w.1,w.2) ↔ p.raised n values w := detected c v

theorem silent (x : Region.Reference.State σ) : ¬({} : Probe σ).focus.location x := by
  rcases x with ⟨_|⟨f,ks,m⟩,t⟩
  · rintro (v|v) <;> cases v
  cases ks
  · rintro (⟨_,_,_,_,_,_,_,_,_,_,bad⟩|⟨bad,_⟩) <;> exact bad
  · rintro (v|v) <;> cases v

end SmallStep

end Vive.Compiler.Correspondence.Lexical
