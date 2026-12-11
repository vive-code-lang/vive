import Vive.Core.Range.Observations
import Vive.Core.ReferenceHistory
import Vive.Core.OwnerHeaders.Effects
import Vive.Core.RangeReference

namespace Vive.Core.OwnerHeaders
open Reference

theorem header_extent (s : Slots) (i : Nat) :
    Range.extent s i = ((header s i).map Prod.snd).getD (2^64) := rfl

private theorem store_header {s : Slots} (raw : runOp policy s m (.store d idx value) = .ok out) :
    header out.slots i = header s i := by
  obtain ⟨v,stored,next⟩ := Result.bind_ok raw
  cases v <;> try contradiction
  case owner id cells =>
    obtain ⟨pos,_,next⟩ := Result.bind_ok next
    obtain ⟨w,_,done⟩ := Result.bind_ok next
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
        simp only [header,tag,stored,updated,Except.toOption]
        simp [Array.set!_eq_setIfInBounds]
      · exact header_congr (by simp [Array.set!_eq_setIfInBounds,Ne.symm hit])

theorem reference_writes (raw : runOp policy s m op = .ok out) (known : written out.ok op = some ds) :
    ∀ i, i ∉ ds → header out.slots i = header s i := by
  have ordinary : Range.writtenSlots out.ok op = some ds → ∀ i, i ∉ ds → header out.slots i = header s i :=
    fun writes i h => header_congr (Range.reference_writes raw writes i h)
  cases op <;> try exact ordinary known
  case store => exact fun _ _ => store_header raw

/-- A checked callee may change the stored words under a fixed header,
    including on a path which later returns a refusal. -/
theorem reference_header (fixedAt : fixed proc i = true)
    (trace : Analysis.Visit (Reference.RawStep proc policy) start pc s) : header s i = header start i := by
  induction trace with
  | entry => rfl
  | next _ edge prior =>
    apply Eq.trans _ prior
    cases edge with
    | scheduled site event =>
      obtain ⟨_,known,_⟩ := fixed_writes fixedAt site true
      cases event <;> contradiction
    | jump | denied | windowRefused => rfl
    | op atPC raw =>
      obtain ⟨changed,know,outside⟩ := fixed_writes fixedAt atPC _
      exact reference_writes raw know i outside
    | call atPC _ returned =>
      apply header_congr
      apply Range.call_other
      obtain ⟨changed,writes,outside⟩ := fixed_writes fixedAt atPC true
      exact (Option.some.inj writes).symm ▸ outside

end Vive.Core.OwnerHeaders
