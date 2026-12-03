-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical
import ViveProofs.Grammar.Layout.Rules

/-! The physical layout pass aligns its nonempty column stack by
    exactly the dedents of the EBNF layout rule. It emits one right
    brace per pop at the location of the new line head. -/
namespace ViveProofs.Parser.Layout
open Vive.Surface
open Vive.Surface.Frame.Logical.Layout
open Grammar.Layout (Dedents)

def brace (t : Token) := t.toSite.token "}"
def opened (t : Token) := t.toSite.token "{"
def semi (site : Site) := site.token ";"

private theorem match_ok (h : align path first level parents out = .ok (result,rest)) :
    ∃ n, Dedents first.column (level::parents) n (first.column::rest) ∧
      result.toList = out.toList ++ List.replicate n (brace first) := by
  rw [align.eq_def] at h
  split at h
  · rename_i same
    have eq := beq_iff_eq.mp same
    subst level
    cases h
    exact ⟨0,.here,by simp⟩
  · split at h
    · split at h
      · rename_i lower
        obtain ⟨n,d,bytes⟩ := match_ok h
        exact ⟨n+1,.pop lower d,by simpa [brace,List.replicate_succ,List.append_assoc] using bytes⟩
      · cases h
    · cases h
termination_by parents.length

private theorem emit_closes (d : Dedents first.column (level::parents) n (first.column::rest)) (out : Array Token) :
    align path first level parents out = .ok ((out.toList ++ List.replicate n (brace first)).toArray,rest) := by
  cases d with
  | here => rw [align.eq_def]; simp
  | pop lower tail =>
    cases parents with
    | nil => cases tail
    | cons head parents =>
      rw [align.eq_def]
      have ne : level ≠ first.column := Nat.ne_of_gt lower
      simp only [beq_iff_eq,ne,lower,↓reduceIte]
      rw [emit_closes tail]
      simp [brace,List.replicate_succ,List.append_assoc]
termination_by parents.length

theorem align_iff : align path first level parents out = .ok (result,rest) ↔
    ∃ n, Dedents first.column (level::parents) n (first.column::rest) ∧
      result.toList = out.toList ++ List.replicate n (brace first) := by
  refine ⟨match_ok,?_⟩
  rintro ⟨n,d,eq⟩
  rw [emit_closes d,←eq]

theorem pop_count (d : Dedents col levels n out) : levels.drop n = out ∧ levels.length = n + out.length := by
  induction d with
  | here => simp
  | pop _ _ ih => simp [ih.1,ih.2,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem repeat_closes (out : Array Token) (tok : Token) (parents : List Nat) :
    (parents.foldl (fun xs _ => xs.push tok) out).toList = out.toList ++ List.replicate parents.length tok := by
  induction parents generalizing out with
  | nil => simp
  | cons _ _ ih => simp [ih,List.replicate_succ,List.append_assoc]

theorem final_tokens (t : Token) (parents : List Nat) (out : Array Token) :
    (finish t parents out).toList = out.toList ++ List.replicate parents.length (brace t) ++ [brace t,t] := by
  simp [finish,brace,repeat_closes,List.append_assoc]

end ViveProofs.Parser.Layout
