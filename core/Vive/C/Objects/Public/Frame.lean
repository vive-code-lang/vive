-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Public.Storage

namespace Vive.C.Objects.Public
open Machine (extents)
variable {args : Arguments} {get : Values} {p : Pointer} {ds : List Position} {d : Position}

/-- An arbitrary byte outside every result pointer. -/
def Outside (args : Arguments) (ds : List Position) (r off : Nat) :=
  ∀ d ∈ ds, ¬args[d.1]!.pointer.covers d.2.width r off

private theorem pointer {i : Nat} (hit : args[i]? = some (.result p)) : args[i]!.pointer = p := by
  simp [getElem!_def,hit,Binding.pointer]

private theorem saved {heap : Memory} (done : store base args get d heap = some result) :
    ∃ p val, args[d.1]? = some (.result p) ∧ get d.1 = some (.number val) ∧
      p.fits d.2 base heap ∧ result = p.save d.2 val heap := by
  unfold store at done
  obtain ⟨loc,where_,done⟩ := Option.bind_eq_some.mp done
  cases loc <;> try contradiction
  obtain ⟨datum,value,done⟩ := Option.bind_eq_some.mp done
  cases datum <;> try contradiction
  obtain ⟨n,nth,done⟩ := Option.bind_eq_some.mp done
  obtain ⟨_,good,er⟩ := Option.bind_eq_some.mp done
  simp only [guard,Bool.and_eq_true,decide_eq_true_eq] at good
  split at good
  · rename_i h; cases er
    exact ⟨_,_,where_,value,⟨h.1.1,h.1.2,n,nth,h.2⟩,rfl⟩
  · cases good

theorem retained (outside : Outside args ds r off) (ran : publish base args get ds m = some final) :
    final[r]!.data[off]? = m[r]!.data[off]? := by
  induction ds generalizing m with
  | nil => cases ran; rfl
  | cons d ds ih =>
    obtain ⟨_,one,next⟩ := Option.bind_eq_some.mp ran
    obtain ⟨_,_,pos,_,_,rfl⟩ := saved one
    have miss := outside d (.head _)
    rw [pointer pos] at miss
    exact (ih (fun d mem => outside d (.tail _ mem)) next).trans (Pointer.outside miss)

def Separate (args : Arguments) (ds : List Position) :=
  ∀ d ∈ ds, ∀ b ∈ ds, d ≠ b → ∀ j < d.2.width,
    ¬args[b.1]!.pointer.covers b.2.width args[d.1]!.pointer.region (args[d.1]!.pointer.offset.toNat+j)

/-- The final bytes of each result contain its own staged scalar
    when the writable ranges are separate. -/
theorem published (separate : Separate args ds) (member : d ∈ ds) (want : get d.1 = some (.number val))
    (loc : args[d.1]? = some (.result p)) (j : Nat) (lt : j < d.2.width)
    (ran : publish base args get ds m = some final) :
    final[p.region]!.data[p.offset.toNat+j]? = some ((val >>> (8*j).toUInt64).toUInt8) := by
  induction ds generalizing m with
  | nil => cases member
  | cons first ds ih =>
    obtain ⟨mid,one,next⟩ := Option.bind_eq_some.mp ran
    by_cases later : d ∈ ds
    · exact ih (fun d a v b => separate d (.tail _ a) v (.tail _ b)) later next
    · cases (List.mem_cons.mp member).resolve_right later
      obtain ⟨_,_,same,x,fit,rfl⟩ := saved one
      cases loc.symm.trans same
      cases want.symm.trans x
      have keep : Outside args ds p.region (p.offset.toNat+j) := by
        intro b h
        simpa only [pointer loc] using separate d (.head _) b (.tail _ h) (fun eq => later (eq.symm ▸ h)) j lt
      exact (retained keep next).trans (Pointer.stored fit j lt)

theorem staged (done : publish base args get ds m = some final) : Staged ds get := by
  induction ds generalizing m with
  | nil => intro d hit; cases hit
  | cons d ds ih =>
    obtain ⟨_,one,next⟩ := Option.bind_eq_some.mp done
    obtain ⟨_,_,_,got,_⟩ := saved one
    intro pos h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_,got⟩
    · exact ih next _ h

end Vive.C.Objects.Public
