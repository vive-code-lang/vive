-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Output
import ViveProofs.Parser.Family.Scope.Position
import ViveProofs.Parser.Family.Mode.Change

/-! Expansion appends an ordered sequence without changing the prefix. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow)
open Vive.Surface.Frame.FamilyOutput (Buffer)

namespace Output

def Flow (input : Buffer) (rows : List ExpandedRow) (out : Buffer) :=
  out.toList = input.toList ++ rows

private theorem written (s : Buffer) (rows : List ExpandedRow) :
    (rows.foldl Array.push s).toList = s.toList ++ rows := by
  induction rows generalizing s with
  | nil => simp
  | cons r rs ih => rw [List.foldl_cons,ih]; simp

theorem flow_iff : rows.foldl Array.push s = out ↔ Flow s rows out := by
  rw [Flow,←written,Array.toList_inj,eq_comm]

theorem push_flow (s : Buffer) (r : ExpandedRow) : Flow s [r] (s.push r) :=
  flow_iff.mp rfl

theorem Flow.append (h : Flow s left t) (k : Flow t right u) : Flow s (left++right) u := by
  rw [←flow_iff,List.foldl_append,flow_iff.mpr h,flow_iff.mpr k]

theorem Flow.cut (h : Flow s (xs++ys) t) : ∃ u, Flow s xs u ∧ Flow u ys t := by
  rw [←flow_iff,List.foldl_append] at h
  exact ⟨_,flow_iff.mp rfl,flow_iff.mp h⟩

theorem Flow.prefix (h : Flow s xs t) : s.toList <+: t.toList := ⟨xs,h.symm⟩

theorem Flow.unique (h : Flow s xs t) (k : Flow s xs u) : t = u := (flow_iff.mpr h).symm.trans (flow_iff.mpr k)

theorem enclosed_iff {s : Buffer} {run : Except String Buffer} {made : List ExpandedRow → Prop}
    (read : ∀ {mid}, run = .ok mid ↔ ∃ body, made body ∧ Flow (s.push first) body mid) :
    (run >>= fun mid => pure (mid.push last)) = .ok t ↔
      ∃ rows, (∃ body, made body ∧ rows = ([first] ++ body) ++ [last]) ∧ Flow s rows t := by
  let base := s.push first
  have open_ := push_flow s first
  constructor
  · intro got
    obtain ⟨mid,one,close⟩ := Vive.Core.Result.bind_ok got
    obtain ⟨body,rows,flow⟩ := read.mp one
    cases close
    exact ⟨_,⟨body,rows,rfl⟩,(open_.append flow).append (push_flow mid last)⟩
  · rintro ⟨_,⟨body,rows,rfl⟩,done⟩
    let mid := body.foldl Array.push base
    have flow : Flow base body mid := flow_iff.mp rfl
    have close := (open_.append flow).append (push_flow mid last)
    rw [read.mpr ⟨body,rows,flow⟩,←close.unique done]; rfl

end Output

end ViveProofs.Parser.Family
