-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.Reader

/-! Expose a library contract in terms of its declared arguments and
    results. Local slots are omitted from terminal observations, and
    requests retain the exact operands seen by their callees. -/
namespace Vive.Core.Reference.Library.Dialogue

open Machine (Stop frame)
open Provider (Execution)

def visible (arity : Nat) : Stop → Stop
  | .returned ok slots => .returned ok (slots.extract 0 arity)
  | .fault why => .fault why

private theorem extract_iff {out raw : Slots} : raw.extract 0 out.size = out ↔ Prefix out raw := by
  rw [←Array.toList_inj]
  simp [Prefix]

theorem visible_prefix (h : Prefix out raw) :
    visible out.size (.returned ok raw) = .returned ok out :=
  congrArg (Stop.returned ok) (extract_iff.mpr h)

theorem reveal {want : Slots} (obs : visible want.size stop = .returned ok want) :
    ∃ raw, stop = .returned ok raw ∧ Prefix want raw := by
  cases stop with
  | fault => contradiction
  | returned tag raw =>
    obtain ⟨rfl,got⟩ := Stop.returned.inj obs
    exact ⟨raw,rfl,extract_iff.mp got⟩

def Script.trim (n : Nat) : Script → Script
  | .done ok slots => .done ok (slots.extract 0 n)
  | .branch c y f => .branch c (y.trim n) (f.trim n)
  | .call name args r y f => .call name args r (y.trim n) (f.trim n)

variable {script : Script}

@[simp] private theorem Supplied.trim : Supplied p oracle (script.trim n) e host ↔ Supplied p oracle script e host := by
  induction script generalizing e host with
  | done => rfl
  | branch c y f iy if_ | call name args replies y f iy if_ => simp only [Script.trim,Supplied,iy,if_]

private theorem Runs.trim : Runs p oracle (script.trim n) e host tag m k ↔
    ∃ full, Runs p oracle script e host full m k ∧ visible n full = tag := by
  induction script generalizing e host with
  | done =>
    simp only [Script.trim,Runs.done,Env.extract]
    constructor
    · rintro ⟨rfl,rfl,rfl⟩; exact ⟨_,⟨rfl,rfl,rfl⟩,rfl⟩
    · rintro ⟨_,⟨rfl,rfl,rfl⟩,rfl⟩; exact ⟨rfl,rfl,rfl⟩
  | branch c yes no iy ino => cases h : c.holds e <;> simp [Script.trim,Runs.branch,h,iy,ino]
  | call name args r yes no iy ino =>
    have move (b : Bool) (env) (h) :
        Runs p oracle (if b then yes.trim n else no.trim n) env h tag m k ↔
          ∃ full, Runs p oracle (if b then yes else no) env h full m k ∧ visible n full = tag := by
      cases b <;> first | exact iy | exact ino
    simp only [Script.trim,Runs.call,move]
    constructor
    · rintro ⟨ok,slots,mem,host,used,h,full,more,shown⟩
      exact ⟨full,⟨ok,slots,mem,host,used,h,more⟩,shown⟩
    · rintro ⟨full,⟨ok,slots,mem,host,used,h,more⟩,shown⟩
      exact ⟨ok,slots,mem,host,used,h,full,more,shown⟩

def Returned (p : Checked) (oracle : Provider.Oracle σ) (q : CheckedProc) (inputs : Cells)
    (e : Env) (host : σ) (tag : Stop) (m : Memory) (k : σ) :=
  ∃ full, Execution p e.policy oracle (frame q (e.slots inputs)) [] e.mem host full m k ∧
    visible q.decl.args.length full = tag

def Implements (p : Checked) (q : CheckedProc) (inputs : Cells) (script : Script) :=
  ∀ {σ : Type} {oracle : Provider.Oracle σ} {e : Env} {host tag m k}, Supplied p oracle script e host →
    (Returned p oracle q inputs e host tag m k ↔ Runs p oracle script e host tag m k)

def dialogue? (ports : Ports) (p : Checked) (q : CheckedProc) (inputs : Cells) :=
  (summarize? ports p q inputs).map fun r => r.script.trim q.decl.args.length

/-- Verify a proposed dialogue by comparing it with the script derived
    from the actual selected graph. Under supplied callback contracts
    the two descriptions agree in both directions. -/
theorem dialogue_sound (checked : dialogue? ports p q inputs = some script) : Implements p q inputs script := by
  obtain ⟨r,_,rfl⟩ := Option.map_eq_some'.mp checked
  intro σ oracle e host tag m k h
  simp only [Returned, r.sound (Supplied.trim.mp h),Runs.trim]

/-- Source names and dispatch targets of the selected direct calls. -/
def callees (p : Checked) (q : CheckedProc) : List (String × Target) :=
  q.code.toList.filterMap fun
    | .step (.call name ..) .. =>
      (p.findProc? name).map fun callee => (callee.decl.sourceName,target name callee)
    | _ => none

/-- Read the selected callbacks and their profiles from the contract.
    Other procedure calls are transparent to the dialogue reader. -/
def Script.ports : Script → Ports
  | .done .., _ => none
  | .branch _ y n, name => y.ports name <|> n.ports name
  | .call target _ r y n, name => if name = target then some r else (y.ports name <|> n.ports name)

end Vive.Core.Reference.Library.Dialogue
