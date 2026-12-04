-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel.Binding
import ViveProofs.CoreSyntax.Protocol.Parallel.Admission

/-! The invocations selected at a checked gate supply the exact
    lexical marker lists reviewed for their workers. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel
open Vive.Core (Checked CheckedProc)
open Vive.Core.Parallel (Site site)
open Vive.Core.Parallel.Grant (requested allocation)
open Protocol.Parallel (Both)
open Vive.Source (Invocation)

theorem Installed.markers {q : CheckedProc} (h : Installed q.decl pc call) :
    requested q pc = call.binding.grants := by
  obtain ⟨_,loc,eq⟩ := h
  simp [requested,loc,eq,Except.toOption,Option.join]

def PairClaim (q : CheckedProc) (s : Site) (l r : CheckedProc) (x y : Invocation) :=
  Both q.decl.imports l.decl.capabilities.entry r.decl.capabilities.entry
    (allocation q s l.decl r.decl) x.binding.grants y.binding.grants

theorem claims {p : Checked} (checked : Protocol.Parallel.Resolved p q pc) (chosen : site q pc = .ok s)
    (lhs : Installed q.decl s.leftPC a) (yes : Installed q.decl s.rightYes b) (no : Installed q.decl s.rightNo c) :
    ∃ l r, p.findProc? s.left.name = some l ∧ p.findProc? s.right.name = some r ∧
      PairClaim q s l r a b ∧ PairClaim q s l r a c := by
  obtain ⟨_,l,r,h,x,y,proof⟩ := checked
  cases Except.ok.inj (chosen.symm.trans h)
  refine ⟨l,r,x,y,?_⟩
  simp only [PairClaim,←lhs.markers,←yes.markers,←no.markers]
  exact proof

end ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel
