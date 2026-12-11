-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Traces
import Vive.Core.Reference.Refusal
import Vive.Core.Instantiation.ReachProof

/-! Dependencies of a concrete reference entry. Only calls at reachable
    instructions contribute a dependency. Their PCs follow the compiler’s
    feasible edges, including both possible call outcomes. -/
namespace ViveProofs.Packages

open Vive.Core Vive.Core.Reference Vive.Compiler.Correspondence

/-- Follow a chain of ordinary calls from the named root, each at a PC
    reachable from the corresponding procedure's entry. -/
inductive Dependency (p : Checked) (root : String) : String → Prop
  | root : Dependency p root root
  | call (prior : Dependency p root caller) (found : p.findProc? caller = some proc)
      (live : ProcFlow.Visited proc.code pc)
      (site : proc.code[pc]? = some (.step (.call name types args windows) yes no)) :
      Dependency p root name

theorem Dependency.mem {root : String} (h : Dependency p root name) (c : Alignment.Certificate p q root) :
    name ∈ c.names := by
  induction h with
  | root => exact c.rootMem
  | call _ found _ site ih =>
    obtain ⟨_,_,h,_,body⟩ := c.lookup _ ih
    cases Option.some.inj (found.symm.trans h)
    exact body.header.2.2.2.2 _ (List.mem_filterMap.mpr
      ⟨_,Array.mem_toList.mpr (Array.mem_of_getElem? site),rfl⟩)

/-- The active procedure or a parked caller's continuation. -/
def Site (p : Checked) (root : String) (q : CheckedProc) (pc : Nat) :=
  (∃ name, Dependency p root name ∧ p.findProc? name = some q) ∧ ProcFlow.Visited q.code pc

private theorem Site.child {child : String} (here : Site p root q pc)
    (site : q.code[pc]? = some (.step (.call child types args windows) y n)) :
    Dependency p root child := by
  obtain ⟨⟨_,prior,found⟩,live⟩ := here
  exact .call prior found live site

private theorem Site.edge (here : Site p root q pc) (hit : q.code[pc]? = some instr)
    (next : dst ∈ Instr.successors instr) : Site p root q dst :=
  ⟨here.1, .edge here.2 hit next⟩

private theorem Site.resume (here : Site p root q pc)
    (hit : q.code[pc]? = some (.step (.call name types args windows) y n)) (ok : Bool) :
    Site p root q (if ok then y else n) := by
  apply here.edge hit
  change (if ok then y else n) ∈ [y,n]
  cases ok <;> simp

def Parked (p : Checked) (root : String) (stack : List Machine.Continuation) :=
  ∀ k ∈ stack, ∀ ok : Bool, Site p root k.caller.proc (if ok then k.yes else k.no)

private def At (p : Checked) (root : String) : Machine.Next → Prop
  | .next f ks _ => Site p root f.proc f.pc ∧ Parked p root ks
  | .stop .. => True

private theorem advance (step : Provider.Step p policy oracle f ks m host next final)
    (here : Site p root f.proc f.pc) (saved : Parked p root ks) : At p root next := by
  cases step with
  | foreign call =>
    cases call with
    | dispatch site _ _ _ _ => exact ⟨here.resume site _, saved⟩
  | ordinary run =>
    cases InstructionStep.observed run with
    | fault => trivial
    | jump hit => exact ⟨here.edge hit List.mem_cons_self, saved⟩
    | op hit ran => exact ⟨here.edge hit (runOp_successor ran), saved⟩
    | refused hit _ => exact ⟨here.resume hit false, saved⟩
    | call hit _ actual _ =>
      exact ⟨⟨⟨_, here.child hit, Checked.findProc?_eq _ _ ▸ actual⟩, .entry⟩,
        List.forall_mem_cons.mpr ⟨here.resume hit, saved⟩⟩
    | ret _ =>
      cases ks with
      | nil => trivial
      | cons _ _ =>
        obtain ⟨resume, prior⟩ := List.forall_mem_cons.mp saved
        exact ⟨resume _, prior⟩

/-- At every finite prefix, the active instruction and both continuations
    of every parked caller are inside their procedure's feasible graph. -/
theorem sites (found : p.findProc? root = some entry)
    (seen : Provider.Prefix p policy oracle entry args m initial frame ks mem host) :
    Site p root frame.proc frame.pc ∧ Parked p root ks := by
  induction seen with
  | begin => exact ⟨⟨⟨_,.root,found⟩,.entry⟩,by simp [Parked]⟩
  | next _ step prior => exact advance step prior.1 prior.2

/-- Includes calls inside recursive frames and after a callee returns. -/
theorem called (found : p.findProc? root = some entry)
    (seen : Provider.Prefix p policy oracle entry args m initial frame ks mem host)
    (site : frame.proc.code[frame.pc]? = some (.step (.call child types actual windows) yes no)) :
    Dependency p root child := (sites found seen).1.child site

/-- The collector used by specialization reports every actually reached
    direct call inside a local procedure, with its original type arguments. -/
theorem reached_call (found : p.findProc? root = some entry)
    (seen : Provider.Prefix p policy oracle entry args m initial frame ks mem host)
    (site : frame.proc.code[frame.pc]? = some (.step (.call child types actual windows) yes no))
    (local_ : frame.proc.LocalBody) (collected : frame.proc.callSites = .ok cs) :
    (child,types) ∈ cs :=
  (CheckedProc.callSites_iff collected).mpr (.inl ⟨local_,_,_,_,_,_,(sites found seen).1.2,site⟩)

/-- The set of provider identities that the call graph exposes to a root. -/
def Imports (p : Checked) (root : String) (leaf : NativeLeaf) : Prop :=
  ∃ n q, Dependency p root n ∧ p.findProc? n = some q ∧ q.decl.nativeLeaf = some leaf

variable {a b : Provider.Oracle σ}

private theorem step (replies : ∀ leaf, Imports p root leaf → a leaf = b leaf)
    (entry : p.findProc? root = some proc)
    (prior : Provider.Prefix p policy a proc args m initial f ks mem host)
    (ran : Provider.Step p policy a f ks mem host next final) :
    Provider.Step p policy b f ks mem host next final := by
  cases ran with
  | ordinary h => exact .ordinary h
  | foreign call =>
    cases call with
    | dispatch site prep target native reply =>
      have dep := called entry prior site
      rw [replies _ ⟨_,_,dep,Checked.findProc?_eq _ _ ▸ Provider.resolved target,native⟩] at reply
      exact .foreign (.dispatch site prep target native reply)

private theorem path (replies : ∀ leaf, Imports p root leaf → a leaf = b leaf)
    (entry : p.findProc? root = some proc)
    (ran : Surface.Path p policy a first host trace last final)
    (prior : Surface.Reaches p policy a proc args m initial first host) :
    Surface.Path p policy b first host trace last final := by
  induction ran with
  | nil => exact .nil
  | step action _ ih =>
    exact .step (step replies entry prior action) (ih (Surface.Reaches.step prior action))

/-- Changing the oracle outside the root's imports preserves the same
    finite observations, including host states and unwound memory. -/
theorem traces_congr (replies : ∀ leaf, Imports p root leaf → a leaf = b leaf) :
    Surface.Traces p root policy a args mem host trace after final ↔
    Surface.Traces p root policy b args mem host trace after final := by
  constructor <;> rintro ⟨_,_,entry,ran,eq⟩
  · exact ⟨_,_,entry,path replies entry ran Provider.Prefix.begin,eq⟩
  · exact ⟨_,_,entry,path (fun l h => (replies l h).symm) entry ran Provider.Prefix.begin,eq⟩

end ViveProofs.Packages
