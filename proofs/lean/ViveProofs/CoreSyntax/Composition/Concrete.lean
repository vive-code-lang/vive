-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Assembly

/-! Physical target sections whose fragments have been expanded
    derive the full C0 production at their original row boundaries. -/
namespace ViveProofs.CoreSyntax.Composition
open Ebnf.Assembly (Group Groups)
open Vive.Core (Line)

def located (path raw : String) := locate path (words true raw)

private theorem target_group (t : Target cg s) : Group cg [located path s] := by
  unfold Target at t
  split at t
  · rename_i ws e
    exact ⟨_,_,_,rfl,e,t,by simp [Ebnf.Assembly.Members]⟩
  · contradiction

private theorem grow {tail : List String} (start : Group cg prev)
    (more : ∀ x ∈ tail, Target cg x ∨ Member cg x) : Groups cg (prev ++ tail.map (located path)) := by
  induction tail generalizing prev with
  | nil => simpa using Groups.one start
  | cons x xs ih =>
    have next : ∀ s ∈ xs, Target cg s ∨ Member cg s := fun s m => more s (.tail _ m)
    rcases more x (.head _) with t | m
    · exact .next start (ih (target_group (path := path) t) next)
    · simpa using ih (start.add (ln := located path x) m) next

theorem coreGroups (s : CoreSections cg xs) : Groups cg (xs.map (located path)) := by
  cases xs with
  | nil => contradiction
  | cons x xs => exact grow (target_group (path := path) s.1) s.2

theorem Assembly.source (src : Assembly cg (Member cg) hd xs) : ∃ body last,
    active true xs = body ++ [last] ∧ words true last = ["end"] ∧
    Ebnf.Assembly.Source cg (locate path (words false hd)) (body.map (located path)) := by
  obtain ⟨head,body,last,e,closing,groups⟩ := src
  obtain ⟨name,s,pref,id,canon,sig⟩ := assembly_pieces head
  exact ⟨body,last,e,closing,name,s,pref,id,canon,sig,coreGroups groups⟩

theorem Assembly.original (r : Ebnf.Reference md) (src : Assembly r.rules (Member r.rules) hd xs) :
    ∃ body last tokens, active true xs = body ++ [last] ∧
      tokens.flatten = words false hd ++ ["\n"] ++ Ebnf.Assembly.content (body.map (located path)) ++ words true last ++ ["\n"] ∧
      Ebnf.Grouped r.rules (.ref "storage-assembly") tokens := by
  obtain ⟨body,last,keep,closing,read⟩ := src.source (path := path)
  obtain ⟨tokens,d,f⟩ := read.original r.assemblyRules
  refine ⟨body,last,tokens,keep,?_,d⟩
  rw [f,closing]
  simp [Ebnf.Assembly.finish,locate,Vive.Core.Line.words,Vive.Source.Instruction.words]

end ViveProofs.CoreSyntax.Composition
