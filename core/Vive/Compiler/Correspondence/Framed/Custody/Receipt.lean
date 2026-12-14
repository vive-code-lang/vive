-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Custody.Parts

namespace Vive.Compiler.Correspondence.Framed.Custody
open Core Reference
open Frame.Order (Actual Event)
variable {p : Frame.Order.Program} {s start : Slots} {q : CheckedProc} {pc : Nat}
  {sample : Sample} {raw ref : Reference.Value}

private theorem command_make (h : FieldLoan.locate p owner keys .loan = .ok (base,path)) :
    (make p owner keys path dst suffix).command = .borrow dst base path := by rw [Loan.command,holder_make h]; rfl

/-- The physical loan is issued in a concrete execution prefix.
    Every component of its source has a protected continuation from
    that same prefix. At its consumption each such component can
    still be read from the appropriate enclosing product. -/
structure Receipt (p : Frame.Order.Program) (q : CheckedProc) (policy : RunPolicy) (start : Slots)
    (pc : Nat) (s : Slots) (log : List Event) (owner : Nat) (keys : List String)
    (base : Nat) (path : PlacePath) (dst : Nat) (sample : Sample) (raw ref : Reference.Value) : Prop where
  typed : FieldLoan.locate p owner keys .loan = .ok (base,path)
  issued : Loan.Origins (.borrow dst base path) p.graph q policy start sample pc s log
  original : liveAt sample.slots base = .ok raw
  selected : select raw path = .ok ref
  received : liveAt s dst = .ok (.reference ref)
  parts : ∀ suffix, Part p.script base suffix →
    let l := make p owner keys path dst suffix
    ∃ depth, l.Carries p.graph q policy start sample pc s log depth ∧
      ∀ x, readFields raw (suffix.map FieldLoan.Node.ordinal) = .ok x → l.place.Visible depth s x

theorem All.receipt (all : All p q i owner keys base path dst)
    (picked : FieldLoan.locate p owner keys .loan = .ok (base,path))
    (size : start.size = q.decl.slots.length) (run : Actual p.graph q policy start pc s log)
    (hit : q.code[pc]? = some (.step (.call name types args ws) y n)) (uses : dst ∈ args)
    (arrived : Frame.Order.Reached p q i pc) :
    ∃ sample raw ref, Receipt p q policy start pc s log owner keys base path dst sample raw ref := by
  obtain ⟨sample,each⟩ := Loan.consumers (.borrow dst base path) size run hit arrived
  have carried suffix (member : Part p.script base suffix) :=
    each (make p owner keys path dst suffix) (command_make picked) (all.2 suffix member) uses
  obtain ⟨first,part⟩ := all.1
  obtain ⟨_,holds⟩ := carried first part
  have issued := holds.issuedAt
  rw [command_make picked] at issued
  obtain ⟨raw,v,from_,stored,selected,_⟩ := holds.holds
  rw [holder_make picked] at from_
  refine ⟨sample,raw,v,picked,issued,from_,selected,stored,?_⟩
  intro suffix member
  obtain ⟨d,run⟩ := carried suffix member
  obtain ⟨again,_,read,_,_,seen⟩ := run.holds
  rw [holder_make picked] at read
  cases Except.ok.inj (from_.symm.trans read)
  rw [part_make] at seen
  exact ⟨d,run,seen⟩

theorem Receipt.authored (r : Receipt p q policy start pc s log owner keys base path dst sample raw ref) :
    FieldLoan.Follows p sample.slots owner keys ref .loan := by
  rw [FieldLoan.Follows.read r.typed,read_select,r.original]
  exact r.selected

theorem Receipt.visible (r : Receipt p q policy start pc s log owner keys base path dst sample raw ref)
    (whole : children p.script base = none) :
    ∃ d ≤ (FieldLoan.trail p owner keys).length, Residence.Place.Visible ⟨owner,FieldLoan.trail p owner keys⟩ d s raw := by
  obtain ⟨d,carried,now⟩ := r.parts [] (.leaf whole)
  have bound := carried.level (by simp [make])
  exact ⟨d,by simpa [make] using bound,by simpa [make] using now raw rfl⟩

theorem Receipt.current (r : Receipt p q policy start pc s log owner keys base path dst sample raw ref)
    (whole : children p.script base = none) (root : FieldLoan.trail p owner keys = []) :
    FieldLoan.Follows p s owner keys ref .loan := by
  obtain ⟨d,bound,x,here,val⟩ := r.visible whole
  simp [root] at bound
  subst d
  have identity : owner = base := by simpa [make,Loan.holder,Residence.Place.slotAt,Residence.Place.storage,root] using holder_make (dst:=dst) (suffix:=[]) r.typed
  simp [Residence.Place.slotAt,Residence.Place.storage,root] at here
  simp [Residence.Place.tailAt,root,readFields,pure,Except.pure] at val
  subst x
  rw [FieldLoan.Follows.read r.typed,read_select,←identity,here]
  exact r.selected

end Vive.Compiler.Correspondence.Framed.Custody
