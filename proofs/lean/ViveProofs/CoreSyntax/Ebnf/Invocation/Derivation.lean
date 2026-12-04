-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Invocation.Display
import ViveProofs.CoreSyntax.Ebnf.Ordinary.Packing

/-! Both directions of call syntax use the productions supplied by the
    reference. Terminal blocks recover the authored physical words. -/
namespace ViveProofs.CoreSyntax.Ebnf.Invocation
open Grammar (Rules)
open Header (Name)

def Accepted (g : Rules) (ts : List String) :=
  Accepts g direct ts ∨ Accepts g tail ts ∨ Accepts g fork ts ∨ Accepts g dispatch ts ∨ Accepts g taildispatch ts

theorem display_iff (r : Ruleset g) : Accepted g ts ↔ ∃ source, Display g source ts := by
  constructor
  · simp only [Accepted,direct,tail,fork,dispatch,taildispatch,name,keyword,name_first,
      sequence (a := opcode),sequence (a := operands),sequence (a := targets),sequence (a := .ref "cut"),
      arguments_iff r.cut,destinations_iff r.edges,CutRule.derive_iff r.cut,targets_iff,fallback_iff,name_iff]
    rintro (d|t|f|i|j)
    · obtain ⟨_,_,rfl,mode,_,_,rfl,n,_,_,rfl,⟨_,args⟩,e,rfl,dst⟩ := d
      exact ⟨_,.invoke mode n args dst⟩
    · obtain ⟨_,rfl,_,_,rfl,n,_,args⟩ := t
      exact ⟨_,.tail n args⟩
    · obtain ⟨_,rfl,_,_,rfl,l,_,_,rfl,w,_,rfl,_,_,rfl,⟨_,cut⟩,_,rfl,_,_,rfl,y,_,rfl,n⟩ := f
      exact ⟨_,.fork l w cut y n⟩
    · obtain ⟨_,rfl,_,_,rfl,t,_,rfl,_,_,rfl,arms,_,rfl,_,_,rfl,⟨_,cut⟩,_,rfl,_,_,rfl,y,_,_,rfl,n,o,rfl,other⟩ := i
      exact ⟨_,.dispatch t arms cut y n other⟩
    · obtain ⟨_,rfl,_,_,rfl,t,_,rfl,_,_,rfl,arms,_,rfl,_,rfl,n⟩ := j
      exact ⟨_,.taildispatch t arms n⟩
  · have lit (s) : Accepts g (.literal s) [s] := literal_iff.mpr rfl
    have named {s} (h : Name s) : Accepts g name [s] := name_iff.mpr ⟨_,rfl,h⟩
    have cut {ws ts} (h : CutRule.Render g ws ts) := (CutRule.derive_iff r.cut).mpr ⟨_,h⟩
    rintro ⟨_,written⟩
    cases written with
    | invoke mode n ins edge =>
      exact .inl (.seq mode (.seq (named n) (.seq ((arguments_iff r.cut).mpr ⟨_,ins⟩)
        ((destinations_iff r.edges).mpr ⟨_,rfl,edge⟩))))
    | tail n ins =>
      right; left
      exact .seq (lit _) (.seq (named n) ((arguments_iff r.cut).mpr ⟨_,ins⟩))
    | fork l w c y n =>
      right; right; left
      exact .seq (lit _) (.seq (named l) (.seq (named w) (.seq (lit _) (.seq (cut c)
        (.seq (lit _) (.seq (named y) (named n)))))))
    | dispatch t arms c y n other =>
      right; right; right; left
      exact .seq (lit _) (.seq (named t) (.seq (lit _) (.seq (targets_iff.mpr arms) (.seq (lit _) (.seq (cut c)
        (.seq (lit _) (.seq (named y) (.seq (named n) (fallback_iff.mpr ⟨_,rfl,other⟩)))))))))
    | taildispatch t arms n =>
      right; right; right; right
      exact .seq (lit _) (.seq (named t) (.seq (lit _) (.seq (targets_iff.mpr arms) (.seq (lit _) (named n)))))

theorem Accepted.instruction (r : Ruleset g) (h : Accepted g ts) : Accepts g (.ref "instruction") ts := by
  rcases h with h|h|h|h|h <;> exact r.forms "instruction" _ (by simp [productions]) vocabulary h

theorem syntax_iff (r : Ruleset g) :
    (∃ ts, Accepted g ts ∧ Display g ws ts) ↔ Form ws := by
  rw [←form_iff r]
  exact ⟨fun ⟨t,_,d⟩ => ⟨t,d⟩,fun ⟨t,d⟩ => ⟨t,(display_iff r).mpr ⟨_,d⟩,d⟩⟩

/-- Keep the exact join of every word's terminals. -/
def Blocks (words terms : List String) := ∃ rows : List (List String), rows.map pack = words ∧ rows.flatten = terms

namespace Blocks
theorem plain (ws) : Blocks ws ws := by
  induction ws with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons w ws ih =>
    obtain ⟨rows,h,rfl⟩ := ih
    exact ⟨[w]::rows,by simp [h],rfl⟩

theorem append (a : Blocks ws ts) (b : Blocks vs us) : Blocks (ws ++ vs) (ts ++ us) := by
  obtain ⟨rows,rfl,rfl⟩ := a
  obtain ⟨more,rfl,rfl⟩ := b
  exact ⟨rows ++ more,by simp,by simp⟩

theorem packed (ts) : Blocks [pack ts] ts := ⟨[ts],rfl,by simp⟩
theorem cut (h : CutRule.Render g ws ts) : Blocks ws ts := by
  rcases h with ⟨rfl,rfl⟩ | ⟨_,rows,rfl,rfl,_⟩
  · exact plain _
  · exact ⟨rows,rfl,rfl⟩

theorem args (h : Arguments g ws ts) : Blocks ws ts := by
  cases h with
  | omitted => exact plain _
  | given _ c => exact (plain _).append (cut c)

theorem display (h : Display g ws ts) : Blocks ws ts := by
  cases h with
  | invoke m n ins edge => exact (packed _).append ((plain [_]).append ((args ins).append (plain _)))
  | tail n ins => exact (plain [_,_]).append (args ins)
  | fork l w c y n => exact (plain [_,_,_,_]).append ((cut c).append (plain _))
  | dispatch tag arms c y n other =>
    exact (plain [_,_,_]).append ((plain _).append ((plain [_]).append ((cut c).append (plain _))))
  | taildispatch => exact plain _
end Blocks

theorem Form.written (r : Ruleset g) (src : Form ws) : Written g (.ref "instruction") ws := by
  obtain ⟨_,ok,shape⟩ := (syntax_iff r).mpr src
  obtain ⟨_,rfl,rfl⟩ := Blocks.display shape
  exact Written.ofParts (ok.instruction r)

end ViveProofs.CoreSyntax.Ebnf.Invocation
