import Vive.Values.RangeReference

namespace Vive.Values.OwnerHeaders
open Reference

/-- Allocation identity and physical word count. Stores may change every cell. -/
def header (s : Slots) (i : Nat) : Option (Option Nat × Nat) :=
  match (liveAt s i).toOption with
  | some (.owner id cells) => some (some id,cells.size)
  | some (.span cells) => some (none,cells.size)
  | some (.reference (.owner _ cells)) => some (none,cells.size)
  | _ => none

theorem header_extent (s : Slots) (i : Nat) :
    Range.extent s i = ((header s i).map Prod.snd).getD (2^64) := by
  unfold Range.extent header readWords
  cases found : liveAt s i with
  | error => simp [found,bind,Except.bind,Except.toOption]
  | ok v =>
    cases v <;> simp [found,bind,Except.bind,pure,Except.pure,Except.toOption,Array.toSubarray,Subarray.size]
    case reference v => cases v <;> simp [bind,Except.bind,pure,Except.pure,Except.toOption,Array.toSubarray,Subarray.size]

private theorem header_eq (same : t[i]? = s[i]?) : header t i = header s i := by
  simp [header,liveAt,same]

private theorem store_header {s : Slots} (raw : runOp policy s m (.store d idx value) = .ok out) :
    header out.slots i = header s i := by
  obtain ⟨v,stored,next⟩ := bind_ok raw
  cases v <;> try contradiction
  case owner id cells =>
    obtain ⟨pos,_,next⟩ := bind_ok next
    obtain ⟨w,_,done⟩ := bind_ok next
    split at done <;> cases done
    · rfl
    · by_cases hit : i = d
      · subst i
        have inside : d < s.size := by
          by_cases present : d < s.size
          · exact present
          · simp [liveAt,Array.getElem?_eq_none (Nat.le_of_not_gt present)] at stored
        have updated : liveAt (s.set! d (some (.owner id (cells.set! pos.toNat w)))) d =
            .ok (.owner id (cells.set! pos.toNat w)) := by
          simp [liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt inside]
        simp only [header,stored,updated,Except.toOption]
        simp [Array.set!_eq_setIfInBounds]
      · exact header_eq (by simp [Array.set!_eq_setIfInBounds,Ne.symm hit])

/-- A cell store changes the payload while preserving its owner header. -/
def written (ok : Bool) (op : Op) : Option (List Nat) :=
  match op with
  | .store .. => some []
  | _ => Range.writtenSlots ok op

theorem reference_writes (raw : runOp policy s m op = .ok out) (known : written out.ok op = some ds) :
    ∀ i, i ∉ ds → header out.slots i = header s i := by
  have ordinary : Range.writtenSlots out.ok op = some ds → ∀ i, i ∉ ds → header out.slots i = header s i :=
    fun writes i h => header_eq (Range.reference_writes raw writes i h)
  cases op <;> try exact ordinary known
  case store => exact fun _ _ => store_header raw

private def unaffected (i : Nat) (op : Op) :=
  (written true op).any fun changed => !changed.contains i

private def keeps (i : Nat) : Instr → Bool
  | .step op .. => unaffected i op
  | _ => true

def fixed (proc : CheckedProc) (i : Nat) := proc.code.all (keeps i)

private theorem kept {proc : CheckedProc} {pc i yes no : Nat} {op : Op} (fixedAt : fixed proc i = true)
    (atPC : proc.code[pc]? = some (.step op yes no)) : unaffected i op = true := by
  obtain ⟨bound,same⟩ := Array.getElem?_eq_some_iff.mp atPC
  simpa [same,keeps] using Array.all_eq_true.mp fixedAt pc bound

private theorem on_edge {op : Op} {i : Nat} (safe : unaffected i op = true) (ok : Bool) :
    ∃ changed, written ok op = some changed ∧ i ∉ changed := by
  cases op <;> cases ok <;> simp_all [unaffected,written,Range.writtenSlots,List.contains_iff_mem]

/-- A checked callee may change the stored words under a fixed header,
    including on a path which later returns a refusal. -/
theorem reference_header (fixedAt : fixed proc i = true)
    (trace : Optimize.Visit (Range.RawStep proc policy) start pc s) : header s i = header start i := by
  induction trace with
  | entry => rfl
  | next _ edge prior =>
    apply Eq.trans _ prior
    cases edge with
    | jump | windowRefused => rfl
    | op atPC raw =>
      obtain ⟨changed,know,outside⟩ := on_edge (kept fixedAt atPC) _
      exact reference_writes raw know i outside
    | call atPC _ returned =>
      apply header_eq
      apply Range.call_other
      simpa [unaffected,written,Range.writtenSlots,List.contains_iff_mem] using kept fixedAt atPC

end Vive.Values.OwnerHeaders
