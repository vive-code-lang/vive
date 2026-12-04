-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Focus
import Vive.Compiler.Correspondence.Regions.Invocation

/-! Before a physical call, its prepared inputs and world describe
    the request that would enter its selected worker. Ordinary
    primitive instructions have no such observation. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace SmallStep
open Core Reference
open Region.Reference (World depth)

abbrev SignalSet (σ : Type) := String → Slots → World σ → Prop

structure Probe (σ : Type) where
  wanted : Interest (World σ) := fun _ _ _ => False
  raised : SignalSet σ := fun _ _ _ => False

def raisedAt (goal : SignalSet σ) : Region.Reference.State σ → Prop
  | (.next f [] m,h) =>
    ∃ n ts regs ws y z vals parents, f.proc.code[f.pc]? = some (.step (.call n ts regs ws) y z) ∧
      prepareCall f.slots regs ws = .ok (some (vals,parents)) ∧ goal n vals (m,h)
  | _ => False

def Probe.focus (p : Probe σ) : Focus (World σ) (Region.Reference.State σ) := ⟨p.wanted,raisedAt p.raised⟩

def Probe.gate (p : Probe σ) (arbiter : Option String) (w : World σ) := ∃ n ∈ arbiter, p.raised n #[] w

theorem raised_here (c : f.proc.code[f.pc]? = some (.step (.call n ts regs ws) y z))
    (v : prepareCall f.slots regs ws = .ok (some (values,parents))) :
    raisedAt goal (.next f [] w.1,w.2) ↔ goal n values w := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,loc,prepared,test⟩
    cases Option.some.inj (c.symm.trans loc)
    cases Except.ok.inj (v.symm.trans prepared)
    exact test
  · exact fun test => ⟨_,_,_,_,_,_,_,_,c,v,test⟩

theorem quiet (ran : Machine.advance p policy f [] mem = .ok z) (local_ : depth z = 0) :
    ¬raisedAt goal (.next f [] mem,state) := by
  rintro ⟨n,_,_,_,_,_,_,_,site,prep,_⟩
  simp only [Machine.advance,site,prep,bind,Except.bind] at ran
  cases found : Machine.findProc p n <;> simp [found] at ran
  split at ran <;> cases ran
  contradiction

theorem silent (x : Region.Reference.State σ) : ¬raisedAt ({} : Probe σ).raised x := by
  unfold raisedAt
  split
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,bad⟩; exact bad
  · exact id

end SmallStep

end Vive.Compiler.Correspondence.Lexical
