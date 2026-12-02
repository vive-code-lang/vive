-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Destination.Worker

namespace Vive.Core.Destination.Worker
open Reference

/-- A worker may call an issuer returning a ticket on its success edge.
    All other calls receive neither the tracked ticket nor its view. -/
structure Profile where
  proc : CheckedProc
  regs : Registers

abbrev Profile.held (p : Profile) (pc : Nat) := p.proc.occupiedAt pc p.regs.ticket
abbrev Cursor.profile (f : Cursor) : Profile := ⟨f.frame.proc,f.regs⟩

def Profile.plain (p : Profile) (pc : Nat) (op : Op) (yes no : Nat) :=
  p.regs.kept op && p.held yes == p.held pc && p.held no == p.held pc

def Profile.handoff (p child : Profile) (pc : Nat) (name : String) (args : List Nat)
    (yes no : Nat) :=
  child.proc.decl.name == name && p.regs.binds child.regs args &&
  child.held 0 == p.held pc && p.held yes && !p.held no

def Profile.checkAt (p : Profile) (child : Option Profile) (gives : Bool) (pc : Nat) : Instr → Bool
  | .fault => false
  | .ret ok => p.held pc == (gives && ok)
  | .jump to => p.held to == p.held pc
  | .step (.destination op) yes no =>
    p.regs.action (p.held pc) (p.held yes) true op &&
      p.regs.action (p.held pc) (p.held no) false op
  | .step (.call name ts args windows) yes no =>
    windows.isEmpty && (p.plain pc (.call name ts args windows) yes no ||
      child.any fun q => p.handoff q pc name args yes no)
  | .step op yes no => localOp op && p.plain pc op yes no

/-- This extra proof profile recognizes a control-flow graph. It imposes
    no source-language restriction. Occupancy comes from the real checker. -/
def Profile.accepts (p : Profile) (child : Option Profile) (gives : Bool) :=
  !p.held 0 && (List.range p.proc.code.size).all fun pc =>
    (p.proc.code[pc]?).any (p.checkAt child gives pc)

variable {p : Profile} {pc : Nat}

theorem Profile.atPC (checked : p.accepts child gives = true)
    (atPC : p.proc.code[pc]? = some instr) : p.checkAt child gives pc instr = true := by
  have inside := (Array.getElem?_eq_some_iff.mp atPC).1
  have found := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 pc (List.mem_range.mpr inside)
  simpa [atPC] using found

theorem Profile.returned (checked : p.accepts child gives = true)
    (ret : p.proc.code[pc]? = some (.ret ok)) : p.held pc = (gives && ok) :=
  beq_iff_eq.mp (Profile.atPC checked ret)

theorem Profile.act (checked : p.accepts child gives = true)
    (ins : p.proc.code[pc]? = some (.step (.destination op) yes no)) (ok : Bool) :
    p.regs.action (p.held pc) (p.held (if ok then yes else no)) ok op = true := by
  obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp (Profile.atPC checked ins)
  cases ok <;> assumption

theorem Profile.keeps (checked : p.plain pc op yes no = true) (ok : Bool) :
    p.regs.kept op = true ∧ p.held (if ok then yes else no) = p.held pc := by
  simp only [Profile.plain,Bool.and_eq_true,beq_iff_eq] at checked
  exact ⟨checked.1.1,by cases ok <;> simp [checked.1.2,checked.2]⟩

/-- With a designated helper, the call either preserves both registers
    or transfers both and agrees on occupancy at entry and return. -/
theorem Profile.call (checked : p.accepts (some child) gives = true)
    (ins : p.proc.code[pc]? = some (.step (.call name ts args []) yes no)) :
    p.plain pc (.call name ts args []) yes no = true ∨
    p.handoff child pc name args yes no = true := by
  simpa [Profile.checkAt] using Profile.atPC checked ins

theorem Profile.transfers {child : Profile} {ret : Nat} (handoff : p.handoff child pc name args yes no = true)
    (issuer : child.accepts sub true = true)
    (atReturn : child.proc.code[ret]? = some (.ret ok)) :
    child.proc.decl.name = name ∧ p.regs.binds child.regs args = true ∧
    child.held 0 = p.held pc ∧ p.held (if ok then yes else no) = child.held ret := by
  simp only [Profile.handoff,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at handoff
  obtain ⟨⟨⟨⟨name,place⟩,entry⟩,accepted⟩,refused⟩ := handoff
  refine ⟨name,place,entry,?_⟩
  rw [Profile.returned issuer atReturn]
  cases ok <;> assumption

private def registers? : Instr → Option Registers
  | .step (.destination (.claim t v _)) _ _
  | .step (.destination (.fill v t _)) _ _
  | .step (.destination (.cancel v t)) _ _ => some ⟨v,t⟩
  | _ => none

def localTicket (q : CheckedProc) (r : Registers) : Bool :=
  decide (q.decl.args.length ≤ r.ticket ∧ r.ticket < q.decl.slots.length) &&
    q.decl.locals.all (·.byteSource.isNone)

/-- The evidence fields apply to the unmodified checked graphs. -/
structure Certificate (worker issuer : CheckedProc) where
  dst : Registers
  src : Registers
  localOK : localTicket worker dst = true
  workerOK : (Profile.mk worker dst).accepts (some ⟨issuer,src⟩) false = true
  issuerOK : (Profile.mk issuer src).accepts none true = true

def certify? (worker issuer : CheckedProc) : Option (Certificate worker issuer) := do
  let dst ← worker.code.findSome? registers?
  let src ← issuer.code.findSome? registers?
  if h : localTicket worker dst = true ∧ (Profile.mk worker dst).accepts (some ⟨issuer,src⟩) false = true ∧
      (Profile.mk issuer src).accepts none true = true then
    return ⟨dst,src,h.1,h.2.1,h.2.2⟩
  else none

/-- The Reference entry frame has an empty ticket and the supplied view. -/
theorem Certificate.entry {id : Nat} (cert : Certificate worker issuer) (args : Slots)
    (arity : args.size = worker.decl.args.length)
    (view : args[cert.dst.view]? = some (some (.reference (.opaque "destinations" id)))) :
    Valid id ⟨Machine.frame worker args,cert.dst⟩ := by
  obtain ⟨inside,empty⟩ := Bool.and_eq_true_iff.mp cert.localOK
  have ⟨lower,upper⟩ := of_decide_eq_true inside
  have locals : VacantLocals worker worker.decl.locals.length := ⟨rfl,empty⟩
  have free : worker.occupiedAt 0 cert.dst.ticket = false := by
    simpa using (Bool.and_eq_true_iff.mp cert.workerOK).1
  constructor
  · simp only [Machine.frame,entry_vacant_locals locals, Array.getElem?_append_left
      (Array.getElem?_eq_some_iff.mp view).1,view]
  · simp only [Machine.frame,Cursor.held,free,Holds, Bool.false_eq_true,↓reduceIte]
    rw [entry_vacant_locals locals, Array.getElem?_append_right (by omega)]
    simp [Proc.slots] at upper
    have bound : cert.dst.ticket - args.size < worker.decl.locals.length := by omega
    simp [bound]

end Vive.Core.Destination.Worker
