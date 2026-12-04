-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested.Plan
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers.Input
import Vive.Compiler.Correspondence.Framed.Indexed.Progress
import Vive.Compiler.Correspondence.Homes

/-! Read the receiver and replacement after evaluating the RHS.
    Each index operand is an immediate or the word held in its slot.
    Every other slot is carried from the exact same activation. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested
open Core Reference Library FrameOccupancy.Composition
open Workers (Input)

abbrev Usable (g : Checked) (q : CheckedProc) (rows : Rows) (pc : Nat) (a : Plan) :=
  (state rows pc).size = q.decl.slots.length →
    let facts := factsAt g.records q.decl rows pc
    facts[a.root]!.fits (layout g.records a.ty) ∧ facts[a.item]!.present = some true ∧ ∀ i ∈ a.indices, WordOperand facts i

def numbers (s : Slots) : Workers.Numbers := fun i => (readArg s (.reg i)).toOption.getD 0

private theorem numbers_eq (found : readArg s i = .ok n) : (numbers s).value i = n := by
  cases i with
  | lit _ => cases found; rfl
  | reg _ => simp [Workers.Numbers.value,numbers,found,Except.toOption]

structure Initial (a : Plan) (g : Checked) (policy : RunPolicy) (s : Slots) (m : Memory) (x : Input) : Prop where
  slots : x.slots = s
  source : x.numbers = numbers s
  mem : x.mem = m
  policy : x.policy = policy
  root : liveAt s a.root = .ok x.storage
  item : liveAt s a.item = .ok x.item
  shape : Shaped g.records (layout g.records a.ty) x.storage
  coords : ∀ i ∈ a.indices, readArg s i = .ok (x.numbers.value i)

theorem Usable.inputs {a : Plan} (ready : Usable g q (states g q) pc a) (now : Indexed.Current g ⟨q,pc,s⟩ m) :
    ∃ x, Initial a g policy s m x := by
  obtain ⟨_,fits⟩ := now.slots
  obtain ⟨holder,item,indices⟩ := ready (fits.realizes.size_eq.trans now.width)
  obtain ⟨v,live,shape⟩ := fits.operand holder
  obtain ⟨x,get⟩ := fits.live item
  refine ⟨⟨v,x,numbers s,policy,m,s⟩,rfl,rfl,rfl,rfl,live,get,shape,?_⟩
  intro i mem
  obtain ⟨n,found⟩ := fits.word (indices i mem)
  change readArg s i = .ok ((numbers s).value i)
  rw [numbers_eq found]; exact found

def Plan.symbol (a : Plan) (facts : Frame.Homes.Facts) (j : Nat) : Adapter.Symbol Workers.Scalar Workers.Operand :=
  if j = a.root then (Workers.initial []).symbol
  else if j = a.item then Workers.incoming.symbol
  else if Frame.Homes.original facts (.reg j) ∈ a.indices.map (Frame.Homes.original facts) then
    .word (Workers.address (Frame.Homes.original facts (.reg j)))
  else .saved j

def Plan.frame (a : Plan) (facts : Frame.Homes.Facts) (n : Nat) : Workers.Frame := ((List.range n).map (a.symbol facts)).toArray

private theorem register (h : readArg s (.reg i) = .ok n) : s[i]! = some (.word n) := by
  obtain ⟨v,live,ok⟩ := Result.bind_ok h
  cases v <;> try contradiction
  cases ok
  exact source_slot live

variable {policy : RunPolicy}

private theorem allReads (s : Slots) (arg : Arg) : (numbers s).value arg = (readArg s arg).toOption.getD 0 := by
  cases arg <;> rfl

theorem Initial.origin (h : Initial a g policy s m x) (known : Frame.Homes.Holds facts s) (arg : Arg) :
    x.numbers.value (Frame.Homes.original facts arg) = x.numbers.value arg := by
  rw [h.source,allReads,allReads,(Frame.Homes.original_reads known arg).1]

theorem Initial.symbol (h : Initial a g policy s m x) (known : Frame.Homes.Holds facts s) :
    x.env.structured.value (a.symbol facts i) = s[i]! := by
  unfold Plan.symbol
  split
  · subst i; exact (source_slot h.root).symm
  split
  · subst i; exact (source_slot h.item).symm
  split
  · rename_i pass
    obtain ⟨j,mem,eq⟩ := List.mem_map.mp pass
    have read : readArg s (.reg i) = .ok (x.numbers.value j) := by
      rw [←(Frame.Homes.original_reads known (.reg i)).1,←eq,(Frame.Homes.original_reads known j).1]
      exact h.coords j mem
    change some (Reference.Value.word (x.env.number _)) = _
    rw [←eq,Workers.Input.position,h.origin known]
    exact (register read).symm
  · change x.slots[i]! = s[i]!
    rw [h.slots]

theorem Initial.frame (h : Initial a g policy s m x) (known : Frame.Homes.Holds facts s) :
    x.env.structured.slots (a.frame facts s.size) = s := by
  apply Array.ext
  · simp [Plan.frame,Adapter.Env.slots]
  intro i _ bound
  simpa [Plan.frame,Adapter.Env.slots,getElem!_pos,bound] using h.symbol known (i:=i)

end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested
