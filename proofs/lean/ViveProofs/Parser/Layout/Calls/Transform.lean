-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Calls.Step

/-! Exact transformation of the complete input. Physical intervals
    between successful calls are copied in order. Each call surrounds
    its retained, comma-delimited operands with parentheses carrying
    the sites of the first and last consumed argument tokens. -/
namespace ViveProofs.Parser.Layout.Calls
open Vive.Surface
open Vive.Surface.Frame.Logical.Calls
open Vive.Surface.Frame.Logical (placeCalls)

def delimit (ts : Array Token) (ins : Insert) :=
  if ins.call then ts[ins.first]!.toSite.delimiter "(" :: (ins.args.toList ++ [ts[ins.stop-1]!.toSite.delimiter ")"])
  else ins.args.toList

def printed (ts : Array Token) (i j : Nat) : Option Insert → List Token
  | none => slice ts i j
  | some ins => slice ts i ins.first ++ delimit ts ins ++ slice ts ins.stop j

inductive Expansion (ts : Array Token) : Nat → List Token → Prop where
  | done (last : ts.size ≤ i+1) : Expansion ts i (slice ts i ts.size)
  | row (live : i+1 < ts.size) (step : Step ts i j edit) (more : Expansion ts j xs) :
      Expansion ts i (printed ts i j edit ++ xs)

theorem Expansion.exists_ (ts : Array Token) (i) : ∃ result, Expansion ts i result := by
  by_cases live : i+1 < ts.size
  · obtain ⟨j,ins,step⟩ := Step.exists_ ts live
    have progress := (step.bounds live).1
    obtain ⟨xs,tail⟩ := Expansion.exists_ ts j
    exact ⟨_,.row live step tail⟩
  · exact ⟨_,.done (by omega)⟩
termination_by ts.size-i

theorem write (ins : Insert) : (ins.write ts copied acc).toList =
    acc.toList ++ slice ts copied ins.first ++ delimit ts ins := by
  by_cases kind : ins.call <;> simp [Insert.write,delimit,slice,List.append_assoc,kind]

theorem slice_more (ab : a ≤ b) (bc : b ≤ c) :
    slice ts a b ++ (slice ts b c ++ tail) = slice ts a c ++ tail := by
  rw [←List.append_assoc,slice_join ab bc]

theorem Expansion.spelling (x : Expansion ts i result) (bound : i ≤ ts.size) (fits : copied ≤ i)
    (initial : copied = 0 → acc = #[]) :
    (walk ts i copied acc).toList = acc.toList ++ slice ts copied i ++ result := by
  induction x generalizing copied acc with
  | done last =>
    rw [walk,walk.go,if_neg (by omega),List.append_assoc,slice_join fits bound]
    split
    · rename_i zero
      have eq := beq_iff_eq.mp zero
      rw [initial eq,eq]
      simp [slice]
    · simp [slice]
  | @row i j edit xs live step _ ih =>
    obtain ⟨next,hi⟩ := step.bounds live
    rw [step.advance live]
    cases edit with
    | none =>
      dsimp only
      rw [ih hi (by omega) initial]
      simp only [printed,List.append_assoc,slice_more fits (Nat.le_of_lt next)]
    | some ins =>
      have ⟨first,mid,stop⟩ := step.valid.bounds
      dsimp only
      rw [ih hi stop (by intro zero; omega),write]
      simp only [printed,List.append_assoc,slice_more fits first]

private theorem spelling (x : Expansion ts 0 xs) : (placeCalls ts).toList = xs := by
  have h := x.spelling (copied:=0) (acc:=#[]) (Nat.zero_le _) (Nat.le_refl _) (fun _ => rfl)
  simpa [placeCalls,slice] using h

theorem transformed (ts : Array Token) : Expansion ts 0 (placeCalls ts).toList := by
  obtain ⟨xs,model⟩ := Expansion.exists_ ts 0
  rw [spelling model]
  exact model

theorem place_iff : placeCalls ts = out ↔ Expansion ts 0 out.toList :=
  ⟨fun eq => eq ▸ transformed ts,fun h => Array.toList_inj.mp (spelling h)⟩

end ViveProofs.Parser.Layout.Calls
