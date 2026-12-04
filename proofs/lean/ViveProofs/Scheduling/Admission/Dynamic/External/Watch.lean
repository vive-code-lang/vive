-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Path
import Vive.Compiler.Correspondence.Lexical.SmallStep.Reports

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical.SmallStep (raisedAt raised_here)
open Lexical.SmallStep.Requested (Watcher native)

/-- One kind of notice for launch decisions and another for
    native requests, with their actual operands and stores. -/
structure Watch (σ : Type) where
  launch : Store σ → Prop
  service : Watcher (Cursor σ)

def Watch.given (w : Watch σ) (key : String) : Watcher (Cursor σ) := fun leaf args x =>
  (leaf = .external key ∧ w.launch x) ∨ (leaf ≠ .external key ∧ w.service leaf args x)

theorem Watch.own (w : Watch σ) : w.given key (.external key) args x ↔ w.launch x := by simp [given]

theorem Watch.other (w : Watch σ) (h : leaf ≠ .external key) :
    w.given key leaf args x ↔ w.service leaf args x := by simp [given,h]

def Watch.intent (w : Watch σ) : Lexical.SmallStep.Interest (Store σ)
  | .launch ..,_,x => w.launch x
  | .foreign f,args,x => w.service (.external f.symbol) (Lexical.HostFrame.initial f.formals args) x
  | _,_,_ => False

namespace Physical
abbrev notices (p : Checked) (watch : Watcher (Cursor σ)) (x : Point σ) :=
  raisedAt (native p watch) (.next x.frame [] x.memory,x.host)

def observed (p : Checked) (w : Watch σ) (x : Point σ) :=
  (request x.frame ∧ w.launch (x.memory,x.host)) ∨ notices p w.service x

variable {x : Point σ} {p : Checked} {driver : Provider.Oracle σ} {w : Watch σ}

private theorem at_launch (on : request x.frame) : observed p w x ↔ w.launch (x.memory,x.host) := by
  refine ⟨?_,fun h => .inl ⟨on,h⟩⟩
  rintro (⟨_,h⟩|⟨_,_,_,_,_,_,_,_,site,_⟩)
  · exact h
  · rw [ordinary site] at on; cases on

private theorem gated (on : request x.frame) :
    notices (Virtual.graph p) (w.given (Virtual.symbol p)) (lift p x) ↔ w.launch (x.memory,x.host) := by
  obtain ⟨_,_,site,flag⟩ := gate on
  let f := (Virtual.map p).frame x.frame
  have prep : prepareCall f.slots [] [] = .ok (some (#[],[])) := rfl
  unfold notices
  change raisedAt _ (.next f [] x.memory,x.host) ↔ _
  rw [raised_here (w := (x.memory,x.host)) (Virtual.proposed site flag) prep]
  simp [native,Virtual.active,Virtual.service,Watch.own]

private theorem invoked (known : Kept p x) (off : request x.frame = false)
    (asked : notices (Virtual.graph p) (w.given (Virtual.symbol p)) (lift p x)) : notices p w.service x := by
  obtain ⟨key,_,_,_,_,_,_,_,site,prep,q,leaf,sel,atom,hit⟩ := asked
  change (Virtual.worker p x.frame.proc).code[x.frame.pc]? = _ at site
  rw [Virtual.unchanged off] at site
  rw [Virtual.resolve (Virtual.reserved known.1 site)] at sel
  cases found : Machine.findProc p key <;> simp only [found,Except.map] at sel
  · contradiction
  cases Except.ok.inj sel
  have diff := Virtual.private_leaf (List.mem_of_find?_eq_some (Provider.resolved found)) atom
  exact ⟨_,_,_,_,_,_,_,_,site,prep,_,_,found,atom,(w.other diff).mp hit⟩

private theorem invoke (asked : notices p w.service x) :
    notices (Virtual.graph p) (w.given (Virtual.symbol p)) (lift p x) := by
  obtain ⟨_,_,_,_,_,_,_,_,site,prep,q,leaf,sel,atom,hit⟩ := asked
  have line := (Virtual.unchanged (p := p) (ordinary site)).trans site
  have diff := Virtual.private_leaf (List.mem_of_find?_eq_some (Provider.resolved sel)) atom
  exact ⟨_,_,_,_,_,_,_,_,line,prep,_,_,Virtual.resolves sel,atom,(w.other diff).mpr hit⟩

theorem signal (known : Kept p x) :
    notices (Virtual.graph p) (w.given (Virtual.symbol p)) (lift p x) ↔ observed p w x := by
  cases on : request x.frame
  · simp only [observed,on,Bool.false_eq_true,false_and,false_or]
    exact ⟨invoked known on,invoke⟩
  · exact (gated on).trans (at_launch on).symm

def Pending (p : Checked) (pol : RunPolicy) (driver : Provider.Oracle σ) (w : Watch σ) (root : Point σ) :=
  ∃ x, Track p pol driver root x ∧ observed p w x

theorem pending (found : Machine.findProc p key = .ok q) :
    Lexical.SmallStep.Requested.Pending (Virtual.graph p) pol (supply p pol driver) (w.given (Virtual.symbol p))
      (Virtual.worker p q) args m s ↔ Pending p pol driver w (launch q args m s) := by
  constructor
  · rintro ⟨f,ks,mem,t,reach,asked⟩
    let y : Point σ := ⟨f,ks,mem,t⟩
    have path : Past p pol driver q args m s y := reach
    obtain ⟨x,past,eq⟩ := (past_iff found).mp path
    change notices _ _ y at asked
    rw [←eq] at asked
    exact ⟨x,past,(signal (Prefix.known found past)).mp asked⟩
  · rintro ⟨x,past,asked⟩
    exact ⟨_,_,_,_,Prefix.past found past,(signal (Prefix.known found past)).mpr asked⟩

end Physical

end ViveProofs.Scheduling.Admission.Dynamic.External
