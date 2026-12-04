-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Divergence.Transitions
import Vive.Core.Reference.InstructionStep

/-!
# Returned calls within a supplied procedure

One turn of the active frame follows a jump, a primitive
operation, a refused preflight, or a resumed call. The latter
allows any returned slots and outcome. An infinite run must
continue at one of these turns or inside a called worker.
The caller decomposition uses the actual serial transitions
and applies to arbitrary partial native providers.
-/
namespace ViveProofs.Ownership.Termination
open Vive.Core Reference

open ViveProofs.Divergence (Diverges Configuration)
open Ownership.Divergence (Busy)

def Quiet (g : Checked) (name : String) :=
  ∀ {σ} policy (oracle : Provider.Oracle σ) args m h, ¬ Busy g policy oracle name args m h

def Stops (g : Checked) (q : CheckedProc) (i : Nat) (s : Slots) :=
  ∀ {σ} policy (oracle : Provider.Oracle σ) m h, ¬ Diverges g policy oracle ⟨⟨q,i,s⟩,[],m,h⟩

def Invokes (q : CheckedProc) (i : Nat) (name : String) :=
  ∃ ts args ws y n, q.code[i]? = some (.step (.call name ts args ws) y n)

def Children (g : Checked) (q : CheckedProc) (i : Nat) :=
  ∀ name, Invokes q i name → Quiet g name

inductive Turn (q : CheckedProc) (i : Nat) (s : Slots) : Nat → Slots → Prop where
  | jump (site : q.code[i]? = some (.jump j)) : Turn q i s j s
  | op (site : q.code[i]? = some (.step op y n)) (ran : runOp policy s mem op = .ok out) :
      Turn q i s (if out.ok then y else n) out.slots
  | refused (site : q.code[i]? = some (.step (.call name ts args ws) y n))
      (pre : prepareCall s args ws = .ok none) : Turn q i s n s
  | reply {bit : Bool} (site : q.code[i]? = some (.step (.call name ts args ws) y n))
      (pre : prepareCall s args ws = .ok (some (actual,parents))) :
      Turn q i s (if bit then y else n) (restoreArgs (moveArgs s args) args (restoreParents parents out))

private def Longer (g : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (k : σ) : Machine.Next → Prop
  | .next f ks m => Diverges g policy oracle ⟨f,ks,m,k⟩
  | .stop .. => False

variable {g : Checked} {policy : RunPolicy} {oracle : Provider.Oracle σ}

private theorem ended (calls : Children g q i) (ready : ∀ {j t}, Turn q i s j t → Stops g q j t)
    (step : Provider.Step g policy oracle ⟨q,i,s⟩ [] m h stage k) (inf : Longer g policy oracle k stage) : False := by
  cases step with
  | foreign action =>
    cases action with
    | dispatch site pre _ _ _ => exact ready (.reply site pre) policy oracle _ _ inf
  | ordinary ran =>
    cases InstructionStep.observed ran with
    | fault | ret => exact inf
    | jump site => exact ready (.jump site) policy oracle _ _ inf
    | op site effect_ => exact ready (.op site effect_) policy oracle _ _ inf
    | refused site pre => exact ready (.refused site pre) policy oracle _ _ inf
    | call site pre lookup local_ =>
      have quiet := calls _ ⟨_,_,_,_,_,site⟩ policy oracle
      rename_i args windows y n actual parents callee
      let saved : Machine.Continuation := ⟨⟨q,i,moveArgs s args⟩,args,parents,y,n⟩
      let child : Configuration σ := ⟨Machine.frame callee actual,[],m,h⟩
      change Diverges g policy oracle (child.under saved []) at inf
      rcases Diverges.under_iff.mp inf with inner | ⟨bit,out,_,_,_,later⟩
      · exact quiet _ _ _ ⟨callee,by simp [Machine.findProc,lookup],local_,inner⟩
      · exact ready (.reply site pre) policy oracle _ _ later

theorem stops (calls : Children g q i) (ready : ∀ {j t}, Turn q i s j t → Stops g q j t) : Stops g q i s := by
  intro σ policy oracle m h inf
  obtain ⟨next,step,more⟩ := inf.tail
  exact ended calls ready step more

def Stable (g : Checked) (q : CheckedProc) (pc : Nat) := ∀ slots, Stops g q pc slots

theorem stable (local_ : Machine.findProc g name = .ok q) (body : Stable g q 0) : Quiet g name := by
  rintro σ policy oracle args m h ⟨q',found,_,run⟩
  cases Except.ok.inj (found.symm.trans local_)
  exact body _ policy oracle _ _ run

end ViveProofs.Ownership.Termination
