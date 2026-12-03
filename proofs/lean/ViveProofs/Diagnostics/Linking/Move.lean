-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Linking.Route

/-! Transfer a reached source fault through both specializations of a validated procedure move. -/
namespace ViveProofs.Diagnostics.Linking
open Vive.Core

open Reference Reference.Machine Vive.Compiler.Correspondence
open Link (Frames Saves Valid Certificate)
variable {p q : Checked} {rename : Link.Renaming} {names : List String}


variable (cert : Move.Certificate p q rename root)
variable {u v : CheckedProc}

include cert in
private theorem pair (args : Slots) : ∃ a b, cert.source.findProc? root = some a ∧
    cert.moved.findProc? (rename root) = some b ∧ Frames (worker cert) cert.graph.names (frame a args) (frame b args) := by
  obtain ⟨a,b,src,dst,_⟩ := cert.graph.valid.pair cert.graph.contains
  exact ⟨a,b,src,by rwa [cert.entry] at dst,begin cert.graph src dst args⟩

/-- Both prepared graphs of the actual move certificate have paired
    results at the same fuel, including the two rendered locations. -/
theorem moved (fuel : Nat) (args : Slots) : ∃ a b, cert.source.findProc? root = some a ∧
    cert.moved.findProc? (rename root) = some b ∧ Runs cert.source cert.moved (worker cert) cert.graph.names a b policy args m
      (exec cert.source policy fuel (frame a args) [] m) (exec cert.moved policy fuel (frame b args) [] m) := by
  obtain ⟨a,b,l,r,_⟩ := pair cert args
  exact ⟨a,b,l,r,stock cert.graph l (by rwa [cert.entry]) args fuel⟩

variable (left : cert.selected.meaning.findProc? root = some u)
  (right : cert.reselected.meaning.findProc? (rename root) = some v)

private theorem connect (one : Aligned cert.selected.meaning cert.source f src) (sx : Issuer cert.source src)
    (inside : src.proc.decl.name ∈ cert.graph.names)
    (at_ : Frames (worker cert) cert.graph.names src dst) (sy : Issuer cert.moved dst)
    (two : Aligned cert.moved cert.reselected.meaning dst g) (old : callers xs = callers ks)
    (stack : Saves (worker cert) cert.graph.names xs ys) (new_ : callers ls = callers ys) : Route cert f ks g ls := by
  refine ⟨⟨src,dst,one,sx,at_,sy,two⟩,one.same ▸ inside,?_⟩
  rw [new_,suspended stack,old]

include left right in
theorem movedForward (src : Fault cert.selected.meaning u policy oracle args initial start f ks m out host) :
    ∃ g ls, Fault cert.reselected.meaning v policy oracle args initial start g ls m out host ∧ Route cert f ks g ls := by
  obtain ⟨a,b,l,r,matched⟩ := pair cert args
  have first := (entries cert.selected left l).1
  have last := (entries cert.reselected right r).2
  obtain ⟨x,xs,one,lifted,names_⟩ := selected cert.selected.forward left l first src
  obtain ⟨y,ys,two,linked,stack⟩ := forward cert.graph.valid matched one
  obtain ⟨g,ls,final,source,new_⟩ := selected cert.reselected.backward r right last two
  exact ⟨g,ls,final,connect cert lifted (issuer l one) (coveredFrame cert.graph l one.reached)
    linked (issuer r two) source names_ stack new_⟩

include left right in
theorem movedBack (dst : Fault cert.reselected.meaning v policy oracle args initial start g ls m out host) :
    ∃ f ks, Fault cert.selected.meaning u policy oracle args initial start f ks m out host ∧ Route cert f ks g ls := by
  obtain ⟨a,b,l,r,matched⟩ := pair cert args
  have first := (entries cert.selected left l).2
  have last := (entries cert.reselected right r).1
  obtain ⟨y,ys,two,lowered,new_⟩ := selected cert.reselected.forward right r last dst
  obtain ⟨x,xs,one,linked,stack⟩ := backward cert.graph.valid matched two
  obtain ⟨f,ks,initial_,source,names_⟩ := selected cert.selected.backward l left first one
  exact ⟨f,ks,initial_,connect cert source.swap (issuer l one) (coveredFrame cert.graph l one.reached)
    linked (issuer r two) lowered.swap names_.symm stack new_.symm⟩

end ViveProofs.Diagnostics.Linking
