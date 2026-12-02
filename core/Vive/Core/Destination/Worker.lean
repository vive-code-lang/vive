-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Destination.Reference
import Vive.Core.RangeReference

/-! A ticket can have different registers in a worker and its helper. The
    projection follows both registers through real whole-argument calls. -/
namespace Vive.Core.Destination.Worker
open Reference

structure Registers where
  view : Nat
  ticket : Nat

def Registers.acts (r : Registers) (held : Bool) : DestinationOp Nat Arg → Bool
  | .claim d v _ => !held && d == r.ticket && v == r.view
  | .fill v d _ | .cancel v d => held && d == r.ticket && v == r.view
  | _ => false

/-- Primitive operations with a checked memory-preservation lemma. -/
def localOp : Op → Bool
  | .len .. | .take .. | .cmp .. | .bin .. | .set .. | .inject .. | .move .. => true
  | _ => false

theorem local_memory (small : localOp op = true) (ran : runOp policy s m op = .ok out) :
    out.mem = m := by
  have h : Result.Ensures (fun e => e.mem = m) (runOp policy s m op) := by
    cases op <;> try contradiction
    all_goals simp only [runOp]
    all_goals repeat' first
      | intro _
      | simp only [Result.ensures_bind,Result.ensures_pure]
      | split
      | trivial
  unfold Result.Ensures at h
  exact h out ran

def Registers.kept (r : Registers) (op : Op) :=
  Range.preservesSlot r.view op && Range.preservesSlot r.ticket op

/-- Position in the actual parameter list, accounting for the interpreter's
    ordered return writes. -/
def boundTo (args : List Nat) (actual formal : Nat) :=
  args[formal]? == some actual && !(args.drop (formal+1)).contains actual

def Registers.binds (caller callee : Registers) (args : List Nat) :=
  boundTo args caller.view callee.view && boundTo args caller.ticket callee.ticket

structure Cursor where
  frame : Machine.Frame
  regs : Registers

abbrev Cursor.held (f : Cursor) := f.frame.proc.occupiedAt f.frame.pc f.regs.ticket
abbrev Cursor.index (f : Cursor) := ticketIndex f.frame.slots f.regs.ticket
abbrev Cursor.next (f : Cursor) (pc : Nat) (slots : Slots) : Cursor :=
  ⟨{f.frame with pc,slots},f.regs⟩

structure Valid (id : Nat) (f : Cursor) : Prop where
  view : f.frame.slots[f.regs.view]? = some (some (.reference (.opaque "destinations" id)))
  ticket : Holds f.frame.slots f.regs.ticket f.held

variable {id : Nat} {f g : Cursor}

theorem Valid.index_free (h : Valid id f) (free : f.held = false) : f.index = none := by
  have empty := h.ticket
  simp only [free,Holds,Bool.false_eq_true,↓reduceIte] at empty
  simp [Cursor.index,ticketIndex,empty]

private theorem Holds.inside (h : Holds s i busy) : i < s.size := by
  cases busy
  · exact (Array.getElem?_eq_some_iff.mp h).1
  · obtain ⟨_,h⟩ := h
    exact (Array.getElem?_eq_some_iff.mp h).1

theorem Valid.inside (h : Valid id f) :
    f.regs.view < f.frame.slots.size ∧ f.regs.ticket < f.frame.slots.size :=
  ⟨(Array.getElem?_eq_some_iff.mp h.view).1,Holds.inside h.ticket⟩

private theorem carried (h : Valid id f) (same : g.held = f.held)
    (view : g.frame.slots[g.regs.view]? = f.frame.slots[f.regs.view]?)
    (ticket : g.frame.slots[g.regs.ticket]? = f.frame.slots[f.regs.ticket]?) :
    Valid id g ∧ g.index = f.index := by
  refine ⟨⟨view.trans h.view,?_⟩,?_⟩
  · simpa only [Holds,same,ticket] using h.ticket
  · simp only [Cursor.index,ticketIndex,ticket]

private theorem input (h : boundTo args i j = true) (inside : i < (s : Slots).size) :
    (entrySlots q ((args.map fun a => s[a]!).toArray))[j]? = s[i]? := by
  have hit := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  have formal := (List.getElem?_eq_some_iff.mp hit).1
  unfold entrySlots
  rw [Array.getElem?_append_left (by simpa using formal)]
  simp [List.getElem?_toArray,List.getElem?_map,hit,inside,getElem!_pos s i inside]

private theorem output (h : boundTo args i j = true) (inside : i < (saved : Slots).size)
    (formal : j < (returned : Slots).size) :
    (restoreArgs saved args returned)[i]? = returned[j]? := by
  simp only [boundTo,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at h
  obtain ⟨bound,hit⟩ := List.getElem?_eq_some_iff.mp h.1
  have parts : args.take j ++ i :: args.drop (j+1) = args := by
    rw [← hit, ← List.drop_eq_getElem_cons bound,List.take_append_drop]
  have last := Range.restore_last_actual saved returned (args.take j) (args.drop (j+1)) i inside (by simpa [List.contains_iff_mem] using h.2)
  rw [parts] at last
  simpa [List.length_take,Nat.min_eq_left (Nat.le_of_lt bound),formal,getElem!_pos returned j formal] using last

private theorem unmodified (raw : runOp policy s mem op = .ok out)
    (kept : Range.preservesSlot i op = true) : out.slots[i]? = s[i]? := by
  obtain ⟨_,known,miss⟩ := Range.preservesSlot_on_edge kept out.ok
  exact Range.reference_writes raw known _ miss

/-- The whole-call frame used by the Reference interpreter. -/
abbrev enter (f : Cursor) (q : CheckedProc) (r : Registers) (args : List Nat) : Cursor :=
  ⟨Machine.frame q ((args.map fun i => f.frame.slots[i]!).toArray),r⟩

abbrev resume (f : Cursor) (args : List Nat) (s : Slots) (pc : Nat) :=
  f.next pc (restoreArgs (moveArgs f.frame.slots args) args s)

/-- Each transport uses the production slot update. A call that receives
    neither register may return arbitrary values on either edge. -/
inductive Transport : Cursor → Cursor → Prop where
  | jump {f : Cursor} (ins : f.frame.proc.code[f.frame.pc]? = some (.jump pc)) :
      Transport f (f.next pc f.frame.slots)
  | op {f : Cursor} (ins : f.frame.proc.code[f.frame.pc]? = some (.step op yes no))
      (small : localOp op = true) (kept : f.regs.kept op = true)
      (ran : runOp policy f.frame.slots m op = .ok out) :
      Transport f (f.next (if out.ok then yes else no) out.slots)
  | call {f : Cursor} (ins : f.frame.proc.code[f.frame.pc]? = some (.step (.call name types args []) yes no))
      (kept : f.regs.kept (.call name types args []) = true) (ok : Bool) (returned : Slots) :
      Transport f (resume f args returned (if ok then yes else no))
  | enter {f : Cursor} {q : CheckedProc}
      (ins : f.frame.proc.code[f.frame.pc]? = some (.step (.call q.decl.name types args []) yes no))
      (place : f.regs.binds r args = true) : Transport f (enter f q r args)
  | resume {f caller : Cursor}
      (ins : caller.frame.proc.code[caller.frame.pc]? = some (.step (.call f.frame.proc.decl.name types args []) yes no))
      (ret : f.frame.proc.code[f.frame.pc]? = some (.ret ok))
      (place : caller.regs.binds f.regs args = true)
      (room : caller.regs.view < caller.frame.slots.size ∧ caller.regs.ticket < caller.frame.slots.size) :
      Transport f (resume caller args f.frame.slots (if ok then yes else no))

theorem Transport.carries (step : Transport f g) (h : Valid id f) (edge : g.held = f.held) :
    Valid id g ∧ g.index = f.index := by
  apply carried h edge
  all_goals cases step with
  | jump _ => rfl
  | op _ _ kept ran =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp kept
    first | exact unmodified ran a | exact unmodified ran b
  | call _ kept _ _ =>
    simp [Registers.kept, List.contains_iff_mem] at kept
    first | exact Range.call_other _ _ _ _ kept.1 | exact Range.call_other _ _ _ _ kept.2
  | enter _ place =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp place
    first | exact input a (Array.getElem?_eq_some_iff.mp h.view).1 | exact input b (Holds.inside h.ticket)
  | resume _ _ place room =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp place
    first
    | exact output a (by simpa only [moveArgs_size] using room.1) (Array.getElem?_eq_some_iff.mp h.view).1
    | exact output b (by simpa only [moveArgs_size] using room.2) (Holds.inside h.ticket)

def Registers.action (r : Registers) (before after ok : Bool) (op : DestinationOp Nat Arg) :=
  r.acts before op && Range.preservesSlot r.view (.destination op) && after == issued ok op

private theorem site_of_acts (h : Valid id f) (acts : f.regs.acts f.held op = true) :
    Site f.frame.slots f.regs.view f.regs.ticket op := by
  cases op <;> simp [Registers.acts] at acts
  case claim =>
    obtain ⟨⟨vacant,rfl⟩,rfl⟩ := acts
    exact .claim (by simpa [Holds,vacant] using h.ticket)
  case fill => obtain ⟨⟨_,rfl⟩,rfl⟩ := acts; exact .fill
  case cancel => obtain ⟨⟨_,rfl⟩,rfl⟩ := acts; exact .cancel

/-- Current ticket occupancy and operand identity follow from the worker
    frame. They do not require a test on the arena's reserved bit. -/
theorem Valid.step (h : Valid id f) (present : (m : Memory).arenas[id]? = some cells)
    (ran : runOp policy f.frame.slots m (.destination op) = .ok out)
    (accept : f.regs.action f.held (f.next pc out.slots).held out.ok op = true) :
    Site f.frame.slots f.regs.view f.regs.ticket op ∧
    liveAt f.frame.slots f.regs.view = .ok (.reference (.opaque "destinations" id)) ∧
    Valid id (f.next pc out.slots) := by
  simp only [Registers.action,Bool.and_eq_true,beq_iff_eq] at accept
  obtain ⟨⟨acts,kept⟩,edge⟩ := accept
  have site := site_of_acts h acts
  have origin : liveAt f.frame.slots f.regs.view = .ok (.reference (.opaque "destinations" id)) := by
    simp [liveAt,h.view]
  obtain ⟨_,_,_,next,_⟩ := projects site origin present ran
  exact ⟨site,origin, (unmodified ran kept).trans h.view,edge.symm ▸ next⟩

end Vive.Core.Destination.Worker
