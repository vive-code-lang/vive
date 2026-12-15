-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Parallel.Site

namespace Vive.Core.Reference.ParallelReturn

private theorem whole_call_of_read (ins : Option Instr) (message : String)
    (read : (do
      let some (.step (.call n ts xs []) y f) := ins | throw message
      return (n, ts, xs, y, f) : Result _) = .ok (name, types, slots, yes, no)) :
    ins = some (.step (.call name types slots []) yes no) := by
  split at read
  next => cases read; rfl
  next => contradiction

/-- Every accepted fork names one whole-argument left call and the same right call
    on both left outcomes. The successors come directly from the checked procedure. -/
theorem site_calls (q : CheckedProc) (pc : Nat) (s : Parallel.Site) (admitted : Parallel.site q pc = .ok s) :
    s.gate = pc ∧ q.code[pc]? = some (.step .joinStart s.leftPC s.unstarted) ∧
    (∃ types, q.code[s.leftPC]? = some (.step (.call s.left.name types s.left.slots []) s.rightYes s.rightNo)) ∧
    (∃ types, q.code[s.rightYes]? = some (.step (.call s.right.name types s.right.slots []) s.both s.leftOnly) ∧
      q.code[s.rightNo]? = some (.step (.call s.right.name types s.right.slots []) s.rightOnly s.neither)) := by
  unfold Parallel.site at admitted
  split at admitted
  next _ leftPC unstarted gate =>
    obtain ⟨⟨left, lt, xs, ry, rn⟩, leftCall, fromLeft⟩ := Result.bind_ok admitted
    obtain ⟨⟨right, ts, ys, both, leftOnly⟩, rightYes, fromRight⟩ := Result.bind_ok fromLeft
    obtain ⟨⟨again, us, zs, rightOnly, neither⟩, rightNo, accepted⟩ := Result.bind_ok fromRight
    simp only [bind, Except.bind, pure, Except.pure] at accepted
    split at accepted <;> rename_i equal <;> try contradiction
    simp only [Bool.and_eq_true, beq_iff_eq] at equal
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := equal
    repeat (split at accepted <;> try contradiction)
    cases accepted
    exact ⟨rfl, gate, ⟨lt, whole_call_of_read (q.code[leftPC]?) _ leftCall⟩,
      ⟨ts, whole_call_of_read (q.code[ry]?) _ rightYes, whole_call_of_read (q.code[rn]?) _ rightNo⟩⟩
  next => contradiction

end Vive.Core.Reference.ParallelReturn
