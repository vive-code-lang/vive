-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Body.Position

/-! Assign each emitted instruction to the unique source row whose
    expansion covers its PC. Source declarations and empty labels
    can occupy empty intervals. An expanded call may span multiple
    instructions at one source location. -/
namespace ViveProofs.CoreSyntax.Body
open Vive.Core
open Vive.Frontend.Header (Resolve)
open Vive.Frontend.Body (Reader step start read)

def Assigned (resolve : Resolve) (records : List Record) (fields : List ByteFields) (r : Reader)
    (rows : List Line) (i pc : Nat) (line : Line) :=
  ∃ src before after, rows[i]? = some src ∧ scan resolve records fields r (rows.take i) = .ok before ∧
    step resolve records fields before src = .ok after ∧ before.proc.body.size ≤ pc ∧ after.proc.body[pc]? = some line

private theorem first (head : step resolve records fields r src = .ok mid) :
    Assigned resolve records fields r (src::rest) 0 pc line ↔ r.proc.body.size ≤ pc ∧ mid.proc.body[pc]? = some line := by
  simp [Assigned,scan,head,pure,Except.pure]

private theorem later (head : step resolve records fields r src = .ok mid) :
    Assigned resolve records fields r (src::rest) (i+1) pc line ↔ Assigned resolve records fields mid rest i pc line := by
  simp [Assigned,scan,head,bind,Except.bind]

theorem Assigned.fresh (h : Assigned resolve records fields r rows i pc line) : r.proc.body.size ≤ pc := by
  obtain ⟨_,_,_,_,earlier,_,lo,_⟩ := h
  exact Nat.le_trans (scanned earlier).code.length_le lo

private theorem outside (bound : (rows : Array Line).size ≤ pc) (hit : rows[pc]? = some line) : False := by
  rw [getElem?_neg rows pc (Nat.not_lt.mpr bound)] at hit
  cases hit

theorem Assigned.origin (h : Assigned resolve records fields r rows i pc line) :
    ∃ src, rows[i]? = some src ∧ Stamp (command src) line := by
  obtain ⟨src,_,_,hit,_,one,lo,body⟩ := h
  rcases (step_emits one).2.get body with old | ⟨_,here⟩
  · exact (outside lo old).elim
  · exact ⟨src,hit,here⟩

theorem scan_assigned (run : scan resolve records fields r rows = .ok out) :
    out.proc.body[pc]? = some line ↔ r.proc.body[pc]? = some line ∨ ∃ i, Assigned resolve records fields r rows i pc line := by
  induction rows generalizing r with
  | nil => cases run; simp [Assigned]
  | cons src rows ih =>
    rw [scan,List.foldlM_cons] at run
    obtain ⟨mid,one,rest⟩ := Result.bind_ok run
    rw [ih rest]
    have writes := (step_emits one).2
    constructor
    · rintro (hit | ⟨i,there⟩)
      · rcases writes.get hit with old | ⟨lo,_⟩
        · exact .inl old
        · exact .inr ⟨0,(first one).mpr ⟨lo,hit⟩⟩
      · exact .inr ⟨i+1,(later one).mpr there⟩
    · rintro (old | ⟨i,where_⟩)
      · exact .inl (writes.retain old)
      · cases i with
        | zero => exact .inl ((first one).mp where_).2
        | succ i => exact .inr ⟨i,(later one).mp where_⟩

theorem Assigned.unique (h : Assigned resolve records fields r rows i pc line)
    (g : Assigned resolve records fields r rows j pc line') : i = j ∧ line = line' := by
  induction rows generalizing r i j with
  | nil => simp [Assigned] at h
  | cons src rows ih =>
    have next : ∃ mid, step resolve records fields r src = .ok mid := by
      obtain ⟨_,_,_,hit,pre,run,_⟩ := h
      cases i with
      | zero => cases hit; cases pre; exact ⟨_,run⟩
      | succ i => obtain ⟨_,one,_⟩ := Result.bind_ok pre; exact ⟨_,one⟩
    obtain ⟨mid,one⟩ := next
    cases i <;> cases j
    case zero.zero => exact ⟨rfl,Option.some.inj (((first one).mp h).2.symm.trans ((first one).mp g).2)⟩
    case succ.succ =>
      obtain ⟨e,l⟩ := ih ((later one).mp h) ((later one).mp g)
      exact ⟨congrArg Nat.succ e,l⟩
    case zero.succ =>
      have lo := ((later one).mp g).fresh
      have hit := ((first one).mp h).2
      exact (outside lo hit).elim
    case succ.zero =>
      have lo := ((later one).mp h).fresh
      have hit := ((first one).mp g).2
      exact (outside lo hit).elim

theorem read_assigned (run : read resolve records fields loc p body = .ok q) (empty : p.body = #[]) :
    q.body[pc]? = some line ↔ ∃ i, Assigned resolve records fields (start p) body.toList i pc line := by
  obtain ⟨out,parse,_,_,rfl⟩ := read_parts.mp run
  change out.proc.body[pc]? = some line ↔ _
  rw [scan_assigned parse]
  simp [start,empty]

end ViveProofs.CoreSyntax.Body
