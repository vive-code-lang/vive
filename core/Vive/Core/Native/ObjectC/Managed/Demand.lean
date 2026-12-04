-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Managed.Choice
import Vive.Core.Reference.Machine

namespace Vive.Core.Native.ObjectC.Managed
open Reference
open C.Objects.Managed (Demand Permit Action)
namespace Source

def demand (m : Memory) (sparse : Bool) (n : UInt64) : Demand := ⟨sparse,n.toNat,m.held,m.attempts⟩

/-- A policy supplies its actual credit and denial decision. Empty
    reservations succeed without consuming an attempt. -/
def permit (cfg : RunPolicy) : Permit := fun d =>
  d.count == 0 || (d.held+d.count ≤ cfg.maxElements && cfg.denyAttempt != some d.attempt)

def choose (d : Demand) (ok : Bool) : RunPolicy :=
  {maxElements := d.held+d.count,denyAttempt := if ok then none else some d.attempt}

theorem request (cfg : RunPolicy) (m : Memory) (sparse : Bool) (n : UInt64) :
    let d := demand m sparse n
    Reference.request (choose d (permit cfg d)) m n.toNat = Reference.request cfg m n.toNat := by
  by_cases empty : n.toNat = 0
  · simp [Reference.request,empty]
  by_cases available : m.held+n.toNat ≤ cfg.maxElements <;> by_cases denied : cfg.denyAttempt = some m.attempts <;>
    simp [Reference.request,choose,permit,demand,empty,available,denied]
  apply Bool.eq_iff_iff.mpr
  simp [denied]

def independent : Core.Op → Bool
  | .alloc .. | .fromWords .. | .joinStart | .destination .. | .cellNew .. | .init .. | .sinit .. | .reserve .. | .shrinkTo .. => false
  | _ => true

private theorem constant {op : Core.Op} (h : independent op) : runOp cfg s m op = runOp other s m op := by
  cases op <;> first | contradiction | rfl

private theorem next_eq (site : f.proc.code[f.pc]? = some (.step op yes no))
    (same : runOp cfg f.slots m op = runOp other f.slots m op) :
    Machine.advance p cfg f ks m = Machine.advance p other f ks m := by
  cases op <;> simp only [Machine.advance,site] <;> simp [same]

def requested (a : Machine.Frame) (m : Memory) (sparse : Bool) (x : Arg)
    (resume : RunPolicy → Option Machine.Next) : Action Machine.Next :=
  match readArg a.slots x with
  | .error _ => .next none
  | .ok n => let d := demand m sparse n; C.Objects.Managed.ask d (resume ∘ choose d)

/-- Expand the policy-sensitive initialization blocks of the
    ordinary machine. All other supported instructions execute
    their actual deterministic transition. -/
def action (p : Checked) (a : Machine.Frame) (ks : List Machine.Continuation) (m : Memory) : Action Machine.Next :=
  let resume := fun cfg => (Machine.advance p cfg a ks m).toOption
  match a.proc.code[a.pc]? with
  | some (.step (.init _ x) ..) => requested a m false x resume
  | some (.step (.sinit _ x) ..) => requested a m true x resume
  | some (.step op ..) => .next (if independent op then resume {} else none)
  | _ => .next (resume {})

def reservation : Op → Option (Bool × Arg)
  | .init _ x => some (false,x)
  | .sinit _ x => some (true,x)
  | _ => none

theorem at_step (site : a.proc.code[a.pc]? = some (.step op y n)) :
    action p a ks m = match reservation op with
      | some (sparse,arg) => requested a m sparse arg (fun cfg => (Machine.advance p cfg a ks m).toOption)
      | none => .next (if independent op then (Machine.advance p {} a ks m).toOption else none) := by
  cases op <;> simp only [action,site,reservation]

private theorem allocated (d : Nat) (get : readArg f.slots x = .ok n) (sparse : Bool)
    (site : f.proc.code[f.pc]? = some (.step (if sparse then .sinit d x else .init d x) y z)) :
    let req := demand m sparse n
    Machine.advance p (choose req (permit cfg req)) f stack m = Machine.advance p cfg f stack m := by
  dsimp only
  apply next_eq site
  cases sparse <;> simp [runOp,get,request,bind,Except.bind]

private theorem apply_ (cfg : RunPolicy) (d : Demand) (reply : Bool → Option Machine.Next) :
    (C.Objects.Managed.ask d reply).run (permit cfg) = reply (permit cfg d) :=
  C.Objects.Managed.ask_run (by intro h; simp [permit,h])

private theorem found {r : Result α} (hit : r.toOption = some x) : r = .ok x := by
  cases r <;> cases hit; rfl

theorem actual (got : (action p frame_ stack m).run (permit cfg) = some next) :
    Machine.advance p cfg frame_ stack m = .ok next := by
  apply found
  unfold action at got
  dsimp only at got
  split at got
  · rename_i d x y z site
    cases read : readArg frame_.slots x <;> simp only [requested,read,apply_,Function.comp_apply] at got <;> try contradiction
    rw [allocated d read false site] at got
    exact got
  · rename_i d x y z site
    cases read : readArg frame_.slots x <;> simp only [requested,read,apply_,Function.comp_apply] at got <;> try contradiction
    rw [allocated d read true site] at got
    exact got
  · rename_i op y z ha hb site
    simp only [Action.run] at got
    split at got <;> try contradiction
    rename_i h
    rw [next_eq (other := cfg) site (constant h)] at got
    simpa using got
  · rename_i excluded
    have same : Machine.advance p {} frame_ stack m = Machine.advance p cfg frame_ stack m := by
      cases read : frame_.proc.code[frame_.pc]? with
      | none => simp [Machine.advance,read]
      | some ins => cases ins <;> first | exact (excluded _ _ _ read).elim | simp [Machine.advance,read]
    simpa [same,Action.run] using got

end Source

end Vive.Core.Native.ObjectC.Managed
