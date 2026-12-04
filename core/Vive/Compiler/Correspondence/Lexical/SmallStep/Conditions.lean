-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Markers

/-! A live physical site is ready if the ordinary interpreter advances
    or a named native invocation has prepared its operands. Detection
    can include an ill-formed site or an unresolved call, allowing a
    verifier to rule both out along all prefixes. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace SmallStep
namespace Requested
open Core Core.Reference
open Region.Reference (World Local activation actual)
abbrev Watcher (σ : Type) := NativeLeaf → Slots → World σ → Prop

def native (g : Checked) (watch : Watcher σ) : SignalSet σ :=
  fun name args w => ∃ q leaf, Machine.findProc g name = .ok q ∧ q.decl.nativeLeaf = some leaf ∧ watch leaf args w


def unexpected (g : Checked) (policy : RunPolicy) (f : Machine.Frame) (w : World σ) :=
  disabled g policy f w ∧ ¬raisedAt (native g (fun _ _ _ => True)) (.next f [] w.1,w.2)

def initial (g : Checked) (watch : Watcher σ) : SignalSet σ :=
  fun n args w => (¬∃ q, Machine.findProc g n = .ok q) ∨ native g watch n args w

def directAt (g : Checked) (policy : RunPolicy) (watch : Watcher σ) :=
  flagged (initial g watch) (disabled g policy)

variable {w : World σ} {watch : Watcher σ}

theorem known (site : f.proc.code[f.pc]? = some (.step (.call n ts regs ws) y z))
    (prepared : prepareCall f.slots regs ws = .ok (some (args,parents))) (found : Machine.findProc g n = .ok q)
    (local_ : q.decl.nativeLeaf = none) : ¬disabled g policy f w := by
  let k := Region.Reference.saved f regs parents y z
  have go : Machine.advance g policy f [] w.1 = .ok (.next (Machine.frame q args) [k] w.1) := by
    simp [Machine.advance,site,prepared,found,local_,k,Region.Reference.saved,bind,Except.bind,pure,Except.pure]
  exact fun no => no ⟨_,go⟩

theorem unknown (site : f.proc.code[f.pc]? = some (.step (.call n ts regs ws) y z))
    (prepared : prepareCall f.slots regs ws = .ok (some (args,parents))) (missing : Machine.findProc g n = .error msg) :
    disabled g policy f w := by
  simp [disabled,Machine.advance,site,prepared,missing,bind,Except.bind]

theorem classified : directAt g policy watch (.next f [] w.1,w.2) ↔
    raisedAt (native g watch) (.next f [] w.1,w.2) ∨ unexpected g policy f w := by
  by_cases prepared : raisedAt (fun _ _ _ => True) (.next f [] w.1,w.2)
  · obtain ⟨n,_,_,_,_,_,_,_,site,pref,_⟩ := prepared
    simp only [directAt,detected site pref,unexpected,raised_here site pref]
    cases hit : Machine.findProc g n with
    | error why =>
      have h : disabled g policy f w := unknown site pref hit
      simp [initial,native,hit,h]
    | ok q =>
      cases typ : q.decl.nativeLeaf with
      | some leaf => simp [initial,native,hit,typ]
      | none =>
        have h : ¬ disabled g policy f w := known site pref hit typ
        simp [initial,native,hit,typ,h]
  · have none_ (signal : SignalSet σ) : ¬raisedAt signal (.next f [] w.1,w.2) :=
      fun seen => prepared (raised_mono (fun _ _ _ _ => True.intro) seen)
    simp [directAt,flagged,unprepared,none_,unexpected]

end Requested

end SmallStep

end Vive.Compiler.Correspondence.Lexical
