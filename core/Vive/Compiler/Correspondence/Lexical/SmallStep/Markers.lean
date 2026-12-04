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

def raisedAt (goal : SignalSet σ) : Region.Reference.State σ → Prop
  | (.next f [] m,h) =>
    ∃ n ts regs ws y z vals parents, f.proc.code[f.pc]? = some (.step (.call n ts regs ws) y z) ∧
      prepareCall f.slots regs ws = .ok (some (vals,parents)) ∧ goal n vals (m,h)
  | _ => False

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

theorem raised_mono {mark other : SignalSet σ} (sub : ∀ n xs w, mark n xs w → other n xs w) (hit : raisedAt mark x) :
    raisedAt other x := by
  unfold raisedAt at hit ⊢
  split at hit <;> try contradiction
  obtain ⟨_,_,_,_,_,_,_,_,site,prep,v⟩ := hit
  exact ⟨_,_,_,_,_,_,_,_,site,prep,sub _ _ _ v⟩

abbrev Defect (σ : Type) := Machine.Frame → World σ → Prop

def disabled (p : Checked) (policy : RunPolicy) : Defect σ :=
  fun f w => ¬∃ next, Machine.advance p policy f [] w.1 = .ok next

def unprepared (test : Defect σ) : Region.Reference.State σ → Prop
  | (.next f [] m,s) => test f (m,s) ∧ ¬raisedAt (fun _ _ _ => True) (.next f [] m,s)
  | _ => False

def flagged (goal : SignalSet σ) (test : Defect σ) (x : Region.Reference.State σ) :=
  raisedAt goal x ∨ unprepared test x

theorem detected (c : f.proc.code[f.pc]? = some (.step (.call n ts regs ws) y z))
    (v : prepareCall f.slots regs ws = .ok (some (values,parents))) :
    flagged goal test (.next f [] w.1,w.2) ↔ goal n values w := by
  constructor
  · rintro (h|⟨_,invalid⟩)
    · exact (raised_here c v).mp h
    · exact (invalid ((raised_here c v).mpr True.intro)).elim
  · exact fun h => .inl ((raised_here c v).mpr h)

theorem unflagged {test : Defect σ} (clear : ∀ f w, test f w → disabled p policy f w)
    (ran : Machine.advance p policy f [] mem = .ok z) (local_ : depth z = 0) : ¬flagged goal test (.next f [] mem,state) := by
  rintro (hit|⟨e,_⟩)
  · exact quiet ran local_ hit
  · exact clear f (mem,state) e ⟨_,ran⟩

end SmallStep

end Vive.Compiler.Correspondence.Lexical
