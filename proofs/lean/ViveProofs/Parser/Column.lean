-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Column

/-! The finite-column reader partitions one row of operands. A member
    step retains the dot and the projected field. Each new head begins
    a cell and the last cut is immediately before the closing bracket. -/
namespace ViveProofs.Parser.Column
open Vive.Surface
open Vive.Surface.Column (member cut head separated scan read?)

inductive Walk (ts : Array Token) (row : Nat) : Nat → Nat → Array (Array Token) → Vive.Surface.Column → Prop
  | project (live : i < ts.size) (line : ts[i].line = row) (dot : member ts start i)
      (rest : Walk ts row start (i+2) cells out) : Walk ts row start i cells out
  | close (live : i < ts.size) (line : ts[i].line = row) (no : ¬member ts start i)
      (last : ts[i].text = "]") (wide : 2 ≤ (cut ts start i cells).size) :
      Walk ts row start i cells ⟨cut ts start i cells,i+1⟩
  | cell (live : i < ts.size) (line : ts[i].line = row) (no : ¬member ts start i) (next : ts[i].text ≠ "]")
      (scalar : head ts[i]) (gap : start = i ∨ separated ts i)
      (rest : Walk ts row i (i+1) (cut ts start i cells) out) : Walk ts row start i cells out

theorem walk (ok : scan ts row start i cells = some out) : Walk ts row start i cells out := by
  rw [scan] at ok
  split at ok
  · rename_i live
    dsimp only at ok
    split at ok
    · contradiction
    · rename_i line
      simp at line
      split at ok
      · rename_i dot
        exact .project live line dot (walk ok)
      · rename_i no
        split at ok
        · rename_i last
          split at ok
          · rename_i wide
            cases ok
            exact .close live line no (beq_iff_eq.mp last) wide
          · contradiction
        · rename_i next
          split at ok
          · rename_i both
            simp at both next
            exact .cell live line no next both.1 both.2 (walk ok)
          · contradiction
  · contradiction
termination_by ts.size-i

theorem Walk.scan (v : Walk ts row start i cells out) : Vive.Surface.Column.scan ts row start i cells = some out := by
  induction v with
  | project live line dot _ ih => rw [Vive.Surface.Column.scan,dif_pos live]; simp [line,dot,ih]
  | close live line no last wide => rw [Vive.Surface.Column.scan,dif_pos live]; simp [line,no,last,wide]
  | cell live line no next scalar gap _ ih =>
    rw [Vive.Surface.Column.scan,dif_pos live]
    simp [line,no,next,scalar,gap,ih]


def Read (ts : Array Token) (opening : Nat) (out : Vive.Surface.Column) :=
  ∃ t, ts[opening]? = some t ∧ t.text = "[" ∧ Walk ts t.line (opening+1) (opening+1) #[] out

theorem recognized : read? ts opening = some out ↔ Read ts opening out := by
  have iff (row start i cells) : scan ts row start i cells = some out ↔ Walk ts row start i cells out := ⟨walk,Walk.scan⟩
  unfold read? Read
  cases h : ts[opening]?
  · simp
  · rename_i t
    by_cases ok : t.text = "[" <;> simp [ok,guard,Alternative.failure,iff]

theorem Walk.bounds (r : Walk ts row start i cells out) :
    i < out.stop ∧ out.stop ≤ ts.size ∧ 2 ≤ out.cells.size := by
  induction r with
  | close live _ _ _ wide => exact ⟨Nat.lt_succ_self _,live,wide⟩
  | project _ _ _ _ ih => omega
  | cell _ _ _ _ _ _ _ ih => omega

def flatten (xs : Array (Array Token)) := xs.toList.flatMap Array.toList

theorem flat_cut : flatten (cut ts start i cells) = flatten cells ++ (ts.extract start i).toList := by
  unfold cut
  split
  · rename_i eq
    simp [beq_iff_eq.mp eq]
  · simp [flatten]

private theorem retained {ts : Array Token} (ab : a ≤ b) (bc : b ≤ c) :
    (ts.extract a b).toList ++ (ts.extract b c).toList = (ts.extract a c).toList := by
  simpa only [Nat.min_eq_left ab,Nat.max_eq_right bc,Array.toList_append] using
    congrArg Array.toList (Array.extract_append_extract (as:=ts) (i:=a) (j:=b) (k:=c))

theorem Walk.payload (r : Walk ts row start i cells out) (earlier : start ≤ i) :
    flatten out.cells = flatten cells ++ (ts.extract start (out.stop-1)).toList := by
  induction r with
  | close _ _ _ _ _ => exact flat_cut
  | project _ _ _ _ ih => exact ih (by omega)
  | cell _ _ _ _ _ _ rest ih =>
    have := rest.bounds
    rw [ih (by omega),flat_cut,List.append_assoc,retained earlier (by omega)]

theorem Read.payload (r : Read ts opening out) :
    opening+1 < out.stop ∧ out.stop ≤ ts.size ∧ 2 ≤ out.cells.size ∧
      flatten out.cells = (ts.extract (opening+1) (out.stop-1)).toList := by
  obtain ⟨_,_,_,p⟩ := r
  obtain ⟨past,live,wide⟩ := p.bounds
  exact ⟨past,live,wide,by simpa [flatten] using p.payload (by omega)⟩

end ViveProofs.Parser.Column
