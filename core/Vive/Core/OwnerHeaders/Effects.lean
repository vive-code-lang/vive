import Vive.Core.WrittenSlots

/-! Track which owner headers an instruction or a checked procedure can change. -/
namespace Vive.Core.OwnerHeaders

/-- A cell store changes the payload while preserving its owner header. -/
def written (ok : Bool) (op : Op) : Option (List Nat) :=
  match op with
  | .store .. => some []
  | _ => Range.writtenSlots ok op

private def unaffected (i : Nat) (op : Op) :=
  (written true op).any fun changed => !changed.contains i

private def keeps (i : Nat) : Instr → Bool
  | .step op .. => unaffected i op
  | _ => true

/-- Every header in a frame with vacant locals and only moves came from an input. -/
def onlyMoves (q : CheckedProc) :=
  q.decl.nativeLeaf.isNone && !q.code.isEmpty && q.decl.locals.all (·.byteSource.isNone) &&
    q.code.all fun | .step op .. => (op matches .move ..) | _ => true

def fixed (proc : CheckedProc) (i : Nat) := proc.code.all (keeps i)

/-- A fixed header is absent from the slots changed on either edge of an instruction. -/
theorem fixed_writes {proc : CheckedProc} {pc i yes no : Nat} {op : Op} (fixedAt : fixed proc i = true)
    (atPC : proc.code[pc]? = some (.step op yes no)) (ok : Bool) :
    ∃ changed, written ok op = some changed ∧ i ∉ changed := by
  obtain ⟨bound,same⟩ := Array.getElem?_eq_some_iff.mp atPC
  have kept : unaffected i op = true := by
    simpa [same,keeps] using Array.all_eq_true.mp fixedAt pc bound
  clear fixedAt atPC bound same
  unfold unaffected written at kept
  unfold written
  split
  · exact ⟨[],rfl,by simp⟩
  · rename_i notStore
    split at kept
    · exact (notStore _ _ _ rfl).elim
    · exact Range.preservesSlot_on_edge kept ok

end Vive.Core.OwnerHeaders
