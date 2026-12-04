-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Resources.Requests.Link
import ViveProofs.Surface

/-! A relocated call can be preceded by silent jumps in the other
    graph. Advance through those jumps before observing its native
    target, prepared operands and world. -/
namespace ViveProofs.Expressions.Resources
open Vive.Core Vive.Compiler.Correspondence

namespace Requests
open Reference Lexical.Owned.Exact
open Lexical.SmallStep (raisedAt)
open Lexical.SmallStep.Requested (Watcher native Pending)
open ViveProofs.Divergence (Configuration Continues Segment)

open ViveProofs.Surface (Path Reaches)
variable {o : Provider.Oracle σ} {w : Watcher σ}

theorem aligned (c : Alignment.Certificate p q root) (first : p.findProc? root = some a)
    (last : q.findProc? root = some b) (local_ : a.decl.nativeLeaf = none)
    (h : Pending p policy o w a xs m host) : Pending q policy o w b xs m host := by
  obtain ⟨_,_,one,two,pair⟩ := c.lookup root c.rootMem
  cases Option.some.inj (first.symm.trans one)
  cases Option.some.inj (last.symm.trans two)
  have initial : Alignment.Related p q c.names (.next (Machine.frame a xs) [] m) (.next (Machine.frame b xs) [] m) := by
    unfold Machine.frame
    rw [←Link.entrySlots_eq pair.header.1]
    exact .next (pair.enter local_) .nil
  obtain ⟨⟨proc,pc,slots⟩,ks,mem,state,ran,at_⟩ := h
  let x : Configuration σ := ⟨⟨proc,pc,slots⟩,ks,mem,state⟩
  have hot : At p w x := at_
  obtain ⟨_,probe_⟩ := (marked x policy).mp hot
  have point : ∀ k, proc.code[pc]? ≠ some (.jump k) := by
    obtain ⟨_,_,_,_,_,_,_,_,site,_⟩ := at_
    intro k jump
    exact (by cases Option.some.inj (site.symm.trans jump))
  have prefix_ : Reaches p policy o a xs m host (.next ⟨proc,pc,slots⟩ ks mem) state := ran
  obtain ⟨_,origin⟩ := ViveProofs.Surface.reaches_iff.mp prefix_
  obtain ⟨_,go,match_⟩ := Path.transfers c.lookup origin initial
  cases match_ with
  | @next _ target _ j _ ls _ _ site saved =>
    obtain ⟨step,raw,_⟩ := site.advance c.lookup saved probe_ point
    let next : Machine.Frame := ⟨target,Alignment.head target j,slots⟩
    have hit : At q w ⟨next,ls,mem,state⟩ := (marked _ policy).mpr ⟨step,raw⟩
    have advance : Path q policy o (.next ⟨target,j,slots⟩ ls mem) state [] (.next next ls mem) state :=
      Path.prepend target.code.size .nil
    exact ⟨next,ls,mem,state,advance.reached (go.reached Provider.Prefix.begin),hit⟩

end Requests

end ViveProofs.Expressions.Resources
