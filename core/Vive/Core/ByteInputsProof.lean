import Vive.Core.ByteInputs
import Vive.Core.RangeReference
import Vive.Core.ReferenceHistory
import Vive.Core.Reference.Preparation

namespace Vive.Core.ByteInputs
open Reference

/-- A successful byte store may write its shared region. It never rebinds a
    descriptor, including a descriptor of an overlapping read-only window. -/
theorem store_preserves_slots {s : Slots} (executed : runOp policy s m (.byteStore d idx a layout) = .ok out) :
    out.slots = s :=
  Array.ext_getElem? (fun i => Range.preservesSlot_sound executed (i := i) rfl)

theorem load_preserves_other {s : Slots} (executed : runOp policy s m (.byteLoad d src idx layout) = .ok out)
    (other : i ≠ d) : out.slots[i]? = s[i]? :=
  Range.preservesSlot_sound executed (by simp [Range.preservesSlot,Range.writtenSlots,other])

private theorem admitted_at {proc : CheckedProc} {pc : Nat} (all : ∀ ins ∈ proc.code.toList, Admitted plan i ins)
    (atPc : proc.code[pc]? = some instr) : Admitted plan i instr :=
  all instr (List.mem_of_getElem? (by simpa using atPc))

private theorem ordinary_step {s : Slots} (raw : runOp policy s m op = .ok out)
    (kept : Admitted plan i (.step op yes no)) : out.slots[i]? = s[i]? := by
  cases op <;> first
    | exact Range.preservesSlot_sound raw kept
    | contradiction

theorem history_slot (keep : CheckedProc → Nat → Prop)
    (stable : ∀ {proc i} {pc : Nat} {op yes no s m out}, keep proc i → proc.code[pc]? = some (.step op yes no) →
      runOp policy s m op = .ok out → out.slots[i]? = s[i]?)
    (passedOn : ∀ {proc i} {pc : Nat} {name types} {args : List Nat} {windows yes no j child}, keep proc i →
      proc.code[pc]? = some (.step (.call name types args windows) yes no) → (i,j) ∈ args.zipIdx →
      p.procs.find? (·.decl.name == name) = some child → keep child j)
    (path : History p policy proc start pc s) :
    ∀ i, keep proc i → s[i]? = start[i]? := by
  induction path with
  | entry => intro _ _; rfl
  | jump _ _ prior | windowRefused _ _ _ prior => exact prior
  | @op proc start pc s op yes no m out _ atPc raw prior =>
    intro i all
    exact (stable all atPc raw).trans (prior i all)
  | @call proc start pc s name types args windows yes no actual parents callee ret returned ok
      _ atPc prepared found child _ prior ihChild =>
    intro i all
    apply Eq.trans _ (prior i all)
    apply Range.restore_preserves_slot
    intro j pair
    exact restore_formal prepared (List.mem_zipIdx_iff_getElem?.mp pair) (ihChild j (passedOn all atPc pair found))

/-- A selected descriptor has the entry value at every reference-machine
    visit. Recursive calls, overlapping shared windows and ordinary refusal
    preserve the descriptor. Earlier writes to its bytes remain visible. -/
theorem preserves_slot (accepted : contains (build p) proc.decl.name i = true)
    (found : p.procs.find? (·.decl.name == proc.decl.name) = some proc)
    (path : History p policy proc start pc slots) : slots[i]? = start[i]? := by
  exact history_slot (fun f j => ∀ ins ∈ f.code.toList, Admitted (build p) j ins)
    (fun all site raw => ordinary_step raw (admitted_at all site))
    (fun all site pair callee => (validated p (admitted_at all site _ (List.mk_mem_zipIdx_iff_getElem?.mp pair)) callee).2)
    path i (validated p accepted found).2

end Vive.Core.ByteInputs
