-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Refinements.Producer

namespace ViveProofs.Packages.Refinements
open Vive.Core Vive.Compiler.Package

open Reference SSA.WordFacts Optimization.WordFacts Optimization.WordFacts.Physical
abbrev context (q : CheckedProc) := contextOf q #[]
abbrev caps (q : CheckedProc) := Thunk.mk fun _ => StoredWord.analyze q true
abbrev own (q : CheckedProc) (rules : Refinement.Contracts) := rules[q.decl.name]?
abbrev obligations (q : CheckedProc) (rules : Refinement.Contracts) := Refinement.query (own q rules) q.decl.args.length rules
abbrev action (q : CheckedProc) (rules : Refinement.Contracts) := Refinement.checkAt q (context q) (caps q) rules (own q rules)

def Passed (q : CheckedProc) (rules : Refinement.Contracts) (pc : Nat) (ids : List Nat) (r : WordContract) :=
  ∃ cache, Accurate (context q) cache ∧ (Refinement.prove q (context q) (caps q) rules pc ids.toArray r cache).1

theorem Passed.bounds {q : CheckedProc} (pass : Passed q rules pc ids r)
    (frame : AtFrame (context q) pc s) (src : Sources q rules pc s)
    (visit : Vive.Analysis.Visit (RawStep q policy) initial pc s) (actual : Supplies s ids.toArray vs)
    (fit : Small r.guards) : Bounded r vs := by
  obtain ⟨cache,valid,hit⟩ := pass
  exact (prove (caps := caps q) frame src visit actual fit cache valid).2 hit

def Property (q : CheckedProc) (rules : Refinement.Contracts) (pc : Nat) :=
  ∀ ins c edge ids, q.code[pc]? = some ins → obligations q rules ins = some (c,edge,ids) →
    ∀ r ∈ c.ranges, r.when = edge → Passed q rules pc ids r

private theorem all {h : σ → Prop} {p : α → Prop} {f : σ → α → Result σ}
    (act : ∀ a x b, h a → f a x = .ok b → h b ∧ p x) (init : h s)
    (ran : List.foldlM f s xs = .ok result_) : h result_ ∧ ∀ x ∈ xs, p x := by
  induction xs generalizing s with
  | nil => cases ran; exact ⟨init,by simp⟩
  | cons x xs ih =>
    rw [List.foldlM_cons] at ran
    obtain ⟨b,first,rest⟩ := Result.bind_ok ran
    obtain ⟨valid,one⟩ := act _ _ _ init first
    obtain ⟨last,many⟩ := ih valid rest
    exact ⟨last,by simpa only [List.forall_mem_cons] using And.intro one many⟩

private theorem range_ {q : CheckedProc} (valid : Accurate (context q) cache)
    (done : Refinement.enforce q (context q) (caps q) rules pc c edge ids cache r = .ok out) :
    Accurate (context q) out ∧ (r.when = edge → Passed q rules pc ids r) := by
  unfold Refinement.enforce at done
  by_cases test : r.when != edge
  · simp only [test,↓reduceIte] at done
    cases done
    exact ⟨valid,fun h => by simp [h] at test⟩
  rw [if_neg test] at done
  simp only [pure_bind] at done
  cases run : Refinement.prove q (context q) (caps q) rules pc ids.toArray r cache with
  | mk got next =>
    simp only [StateT.run,run] at done
    split at done
    · rename_i yes
      cases done
      have recorded := preserves (caps := caps q) (contracts := rules) (args := ids.toArray) (pc := pc) (r := r) valid
      rw [run] at recorded
      exact ⟨recorded,fun _ => ⟨cache,valid,by rw [run]; exact yes⟩⟩
    · contradiction

private theorem action_ {q : CheckedProc} (valid : Accurate (context q) cache)
    (done : action q rules pc cache = .ok out) : Accurate (context q) out ∧ Property q rules pc := by
  have replace_ {i} (e : q.code[pc]? = some i) : q.code[pc]! = i := by simp [getElem!_def,e]
  unfold action Refinement.checkAt at done
  change (match obligations q rules q.code[pc]! with
    | none => Except.ok cache
    | some (c,edge,ids) => c.ranges.foldlM (Refinement.enforce q (context q) (caps q) rules pc c edge ids) cache) = .ok out at done
  cases src : obligations q rules q.code[pc]! with
  | none =>
    rw [src] at done
    cases done
    exact ⟨valid,fun _ _ _ _ at_ get => by rw [←replace_ at_,src] at get; contradiction⟩
  | some t =>
    obtain ⟨c,edge,ids⟩ := t
    simp only [src] at done
    obtain ⟨last,ok⟩ := all (p := fun r => r.when = edge → Passed q rules pc ids r)
      (f := Refinement.enforce q (context q) (caps q) rules pc c edge ids) (fun _ _ _ => range_) valid done
    refine ⟨last,fun _ _ _ _ at_ hit => ?_⟩
    rw [←replace_ at_,src] at hit
    cases hit
    exact ok

private theorem steps (f : Nat → σ → Result σ) (init : σ) (n : Nat) :
    (forIn [:n] init fun pc a => do
      let r ← f pc a
      pure (ForInStep.yield r)) = (List.range n).foldlM (fun a x => f x a) init := by
  rw [Std.Range.forIn_eq_forIn_range']
  simp only [Std.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,←List.range_eq_range']
  simp

private theorem ran {q : CheckedProc} (check : checkRefinements q rules true parallel = .ok ()) :
    ∃ final, (List.range q.code.size).foldlM (fun cache pc => action q rules pc cache) {} = .ok final := by
  unfold checkRefinements at check
  dsimp only at check
  let pass := forIn [:q.code.size] ({} : Cache) fun pc state => do
    let cache ← action q rules pc state
    pure (ForInStep.yield cache)
  have ok : (pass >>= fun _ => pure ()) = .ok () := by
    split at check
    · split at check
      · contradiction
      · exact check
    · exact check
  obtain ⟨final,hit,_⟩ := Result.bind_ok ok
  rw [←steps]
  exact ⟨final,hit⟩

/-- Every declared entry and return query in the actual instruction
table used a sound cache and passed the range proof. -/
theorem inspected {q : CheckedProc} (check : checkRefinements q rules true parallel = .ok ()) : Property q rules pc := by
  intro ins c edge ids atPC
  obtain ⟨_,walk⟩ := ran check
  obtain ⟨_,valid⟩ := all (f := fun cache pc => action q rules pc cache) (p := Property q rules) (fun _ _ _ => action_) .empty walk
  exact valid pc (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp atPC).1) ins c edge ids atPC


end ViveProofs.Packages.Refinements
