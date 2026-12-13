-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Assembly

/-! Physical target sections whose fragments have been expanded
    derive the full C0 production at their original row boundaries. -/
namespace ViveProofs.CoreSyntax.Composition
open Ebnf.Assembly (Group Groups)
open Vive.Core (Line)

theorem Assembly.template (h : Assembly cg (Member cg) hd xs) : SourceAssembly sg cg path hd xs := by
  obtain ⟨head,body,last,e,end_,parts⟩ := h
  refine ⟨head,body,last,e,end_,?_⟩
  cases body with
  | nil => contradiction
  | cons x tail =>
    exact ⟨.inl parts.1,fun v m => (parts.2 v m).elim (fun s => .inr (.inl s)) .inl⟩

theorem SourceAssembly.begin_ (src : SourceAssembly sg cg path hd xs) :
    ∃ first rest last, active true xs = first :: (rest ++ [last]) ∧ words true last = ["end"] ∧
      (Target cg first ∨ Grammar.Sentence sg "fragment-call" path first .mixed) ∧
      ∀ row ∈ rest, Member cg row ∨ Target cg row ∨ Grammar.Sentence sg "fragment-call" path row .mixed := by
  obtain ⟨_,body,last,e,mark,parts⟩ := src
  cases body with
  | nil => contradiction
  | cons x tail => exact ⟨x,tail,last,e,mark,parts⟩

theorem SourceAssembly.concrete_iff
    (silent : ∀ v ∈ active true xs, ¬Grammar.Sentence sg "fragment-call" path v .mixed) :
    SourceAssembly sg cg path hd xs ↔ Assembly cg (Member cg) hd xs := by
  refine ⟨fun src => ?_,Assembly.template⟩
  obtain ⟨first,rest,last,e,mark,head,next⟩ := src.begin_
  rw [e] at silent
  refine ⟨src.1,first::rest,last,e,mark,head.resolve_right (silent first (.head _)),?_⟩
  intro x m
  rcases next x m with member | target | call
  · exact .inr member
  · exact .inl target
  · exact (silent x (.tail _ (List.mem_append_left _ m)) call).elim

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

theorem TypedAssembly.original (r : Ebnf.Reference md) (src : TypedAssembly sg path (CoreSections r.rules) hd xs) :
    Grammar.Sentence sg "assembly-header" path hd .mixed ∧ ∃ body last,
      active true xs = body ++ [last] ∧ words true last = ["end"] ∧
      Ebnf.Accepts r.rules Ebnf.Assembly.sections (Ebnf.Assembly.content (body.map (located path)) ++ Ebnf.Assembly.finish) := by
  obtain ⟨header,body,last,keep,closing,groups⟩ := src
  exact ⟨header,body,last,keep,closing,(coreGroups groups).derives r.assemblyRules⟩

theorem Assembly.source (src : Assembly cg (Member cg) hd xs) : ∃ body last,
    active true xs = body ++ [last] ∧ words true last = ["end"] ∧
    Ebnf.Assembly.Source cg (locate path (words false hd)) (body.map (located path)) := by
  obtain ⟨head,body,last,e,closing,groups⟩ := src
  obtain ⟨name,s,pref,id,canon,sig⟩ := assembly_pieces head
  exact ⟨body,last,e,closing,name,s,pref,.inl id,canon,sig,coreGroups groups⟩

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
