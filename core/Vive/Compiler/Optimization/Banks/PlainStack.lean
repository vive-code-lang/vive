-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Frames
import Vive.Core.Reference.Interleaving.Worker

/-! Track the interpreter selected for a graph of ordinary workers,
including recursive calls that pass all inherited grants back to the
waiting caller. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
open Interleaving (plainCut noGrants)

def Simple (q : Checked) (methods : Methods) (b : CheckedProc) (pc : Nat) : Instr → Prop
  | .ret _ | .jump _ => True
  | .step (.call name _ args []) .. => (name,args.length) ∈ methods.signatures ∧
    (q.findProc? name).any (fun c => decide (Capabilities.callCut b pc c.decl = plainCut))
  | .step op .. => scalar op = true
  | _ => False

instance : Decidable (Simple q methods b pc i) := by unfold Simple; split <;> infer_instance

def plain (q : Checked) (names : Methods) (b : CheckedProc) :=
  decide (∀ i : Fin b.code.size, Simple q names b i.val b.code[i.val])

def serial (q : Checked) (names : Methods) (b : CheckedProc) :=
  plain q names b && names.signatures.all (fun k => (q.findProc? k.1).any (plain q names))

def Runnable (q : Checked) (names : Methods) (b : CheckedProc) :=
  ∀ pc full, Visits names b pc full → ∃ ins, b.code[pc]? = some ins ∧ Simple q names b pc ins

theorem Body.runnable (code : Body a b ⟨names,inner⟩) (allow : plain q names b) : Runnable q names b := by
  intro pc full seen
  obtain ⟨_,_,_,site,_⟩ := accepted (code.all _ _ seen)
  obtain ⟨index,rfl⟩ := Array.getElem?_eq_some_iff.mp site
  exact ⟨_,site,of_decide_eq_true allow ⟨pc,index⟩⟩

def Ready (q : Checked) (names : Methods) :=
  ∀ m ∈ names.signatures, ∃ c, q.findProc? m.1 = some c ∧ c.decl.nativeLeaf = none ∧ Runnable q names c ∧ Allowed names c m.1

theorem Certificate.ready (c : Certificate p q root) (ok : serial q c.methods c.after) :
    Runnable q c.methods c.after ∧ Ready q c.methods := by
  obtain ⟨allowed,all⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨c.accepted.runnable allowed,?_⟩
  intro m member
  obtain ⟨body⟩ := c.linked _ member
  have worker := List.all_eq_true.mp all m member
  rw [body.target] at worker
  exact ⟨body.after,body.target,body.ordinary.2,body.accepted.runnable worker,body.permitted⟩

/-- On a plain cut all capabilities remain with the suspended
activation. Each plain callee starts with the empty grant. -/
def Supplied (held : Standard.Local) := ∃ g : Runtime.Service.Grants, held = g.initial 17

theorem Supplied.partition (h : Supplied held) : Scheduler.partition plainCut held = .ok (noGrants,held) := by
  obtain ⟨_,rfl⟩ := h
  simp [Scheduler.partition,plainCut,noGrants,Standard.runtime,Vive.Link.runtime,LinkProgram.runtime,
    Vive.Frame.runtime,System.runtime,System.divide,Channel.runtime,Runtime.Service.Grants.initial,
    Channel.Rights.left,Channel.Rights.right]
  rfl

theorem Supplied.rejoin (h : Supplied held) : Scheduler.rejoin plainCut noGrants held = .ok held := by
  obtain ⟨_,rfl⟩ := h
  rfl

theorem Supplied.resumed (h : Supplied held) : tailGrants tail noGrants held = held := by
  obtain ⟨_,rfl⟩ := h
  cases tail <;> rfl

inductive PlainStack (q : Checked) (names : Methods) : Context → Standard.Local → Prop where
  | root {b : CheckedProc} (body : Runnable q names b) (granted : Supplied held) : PlainStack q names b held
  | push (caller : PlainStack q names b held) (prior : Visits names b.proc pc full)
      (site : b.proc.code[pc]? = some (.step (.call name types args []) y n)) (child : Runnable q names c) (ret : Allowed names c name) :
      PlainStack q names (b.call c pc s args y n plainCut held rows tail) noGrants

theorem PlainStack.current (path : PlainStack q names b held) : Runnable q names b.proc := by
  cases path <;> assumption

theorem PlainStack.supplied (path : PlainStack q names b held) : Supplied held := by
  cases path
  · assumption
  · exact ⟨⟨0,{},false,false⟩,rfl⟩

end Vive.Compiler.Optimization.Banks
