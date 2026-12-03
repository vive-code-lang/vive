-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Linking.Stock
import ViveProofs.Diagnostics.Transport
import Vive.Compiler.Correspondence.Move

/-! Identify the corresponding sites through a source move and both generic specializations. -/
namespace ViveProofs.Diagnostics.Linking
open Vive.Core

open Reference Reference.Machine Vive.Compiler.Correspondence
open Link (Frames Saves Valid Certificate)
variable {p q : Checked} {rename : Link.Renaming} {names : List String}


/-- Either alignment direction may pass through administrative jumps. -/
def At (p q : Checked) (f g : Frame) := ∃ j,
  Alignment.Point p q f.proc g.proc f.pc j ∧ g.pc = Alignment.head g.proc j

structure Aligned (p q : Checked) (f g : Frame) : Prop where
  same : g.proc.decl.name = f.proc.decl.name
  slots : g.slots = f.slots
  at_ : At p q f g ∨ At q p g f

theorem Aligned.swap (x : Aligned p q f g) : Aligned q p g f :=
  ⟨x.same.symm,x.slots.symm,x.at_.symm⟩

theorem selected (cert : Alignment.Certificate p q name)
    (left : p.findProc? name = some a) (right : q.findProc? name = some b)
    (local_ : a.decl.nativeLeaf = none) (fault : Fault p a policy oracle args initial start f ks m out host) :
    ∃ g ls, Fault q b policy oracle args initial start g ls m out host ∧
      Aligned p q f g ∧ callers ls = callers ks := by
  obtain ⟨proc,idx,ls,src,name_,stack,point⟩ := fault.align cert left right local_
  exact ⟨_,ls,src,⟨name_,rfl,.inl ⟨idx,point,rfl⟩⟩,stack⟩

theorem entries (cert : Selection.Validation src linked graph named root)
    (left : cert.meaning.findProc? root = some a) (right : graph.findProc? root = some b) :
    a.decl.nativeLeaf = none ∧ b.decl.nativeLeaf = none := by
  have local_ : b.decl.nativeLeaf = none := by
    simpa only [right,Option.any_some,Option.isNone_iff_eq_none] using cert.local_
  have pair : Alignment.Body cert.meaning graph cert.forward.names a b := by
    simpa [Alignment.Covered,-Checked.findProc?_eq,left,right] using cert.forward.lookup root cert.forward.rootMem
  exact ⟨pair.header.2.1.trans local_,local_⟩

theorem suspended (save : Saves rename names ks ls) : callers ls = (callers ks).map rename := by
  induction save with
  | empty => rfl
  | push cur _ ih =>
    simp only [callers,List.map_cons]
    rw [(active cur).1]
    exact congrArg (List.cons _) ih

def worker (cert : Move.Certificate before after rename root) :=
  Move.worker cert.selected.context cert.reselected.context rename

variable {cert : Move.Certificate before after rename root}

structure Issuer (p : Checked) (f : Frame) : Prop where
  worker : p.findProc? f.proc.decl.name = some f.proc
  hit : f.proc.code[f.pc]? = some .fault

theorem issuer (found : p.findProc? name = some a) (fault : Fault p a policy oracle args initial start f ks m out host) :
    Issuer p f := ⟨reached_worker found fault.reached,fault.instruction⟩

/-- The two source interpretations and the corresponding concrete
    fault PCs in the graphs prepared on each side of a source move. -/
structure Route (cert : Move.Certificate before after rename root) (f : Frame) (ks : List Continuation)
    (g : Frame) (ls : List Continuation) : Prop where
  issued : ∃ middle target,
    Aligned cert.selected.meaning cert.source f middle ∧ Issuer cert.source middle ∧
    Frames (worker cert) cert.graph.names middle target ∧ Issuer cert.moved target ∧
    Aligned cert.moved cert.reselected.meaning target g
  member : f.proc.decl.name ∈ cert.graph.names
  callers : callers ls = (callers ks).map (worker cert)

theorem Route.worker (r : Route cert f ks g ls) : g.proc.decl.name = Linking.worker cert f.proc.decl.name := by
  obtain ⟨_,_,one,_,pair,_,two⟩ := r.issued
  rw [two.same,(active pair).1,one.same]

theorem Route.slots (r : Route cert f ks g ls) : g.slots = f.slots := by
  obtain ⟨_,_,one,_,pair,_,two⟩ := r.issued
  rw [two.slots,(active pair).2.2,one.slots]

/-- The two reported source workers select the same type arguments
    and the requested renamed instance. -/
theorem Route.instance_ (r : Route cert f ks g ls)
    (original : Selection.instanceOf cert.left f.proc.decl.name = some i) :
    Selection.instanceOf cert.right g.proc.decl.name = some (Move.instanceName rename i) := by
  rw [r.worker]
  exact cert.target r.member original

end ViveProofs.Diagnostics.Linking
