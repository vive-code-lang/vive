-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Lexical.Collect
import ViveProofs.Inference.Templates.Purity.Checked

/-! An unused public scheme may refer to other numeric schemes.
    Follow lexical references through those schemes, then require
    every ordinary helper reachable from them to meet the same
    policy as a concrete worker. -/

namespace ViveProofs.Inference.Templates.Purity

open Vive.Surface Vive.Surface.Elaboration

open Elaboration.Templates (publicStep publicRoots checkPublicPure)
open CallClosure (walk)
open Lexical (References calls_iff)
open ViveProofs.Surface.Rewrite (bind_ok)

def Mentions (env : TypeEnv) (ts : Table) (t : NumericTemplate) (n : String) :=
  ∃ refs, References env ts.contains t refs ∧ n ∈ refs

theorem mentions_iff {ts : Table} (read : References env ts.contains t refs) (n : String) :
    Mentions env ts t n ↔ n ∈ refs := by
  constructor
  · rintro ⟨others,found,mem⟩
    have h := ((calls_iff ..).mpr found).symm.trans ((calls_iff ..).mpr read)
    exact Except.ok.inj h ▸ mem
  · exact fun mem => ⟨refs,read,mem⟩

def openSchemes (env : TypeEnv) (ts : Table) : Graph NumericTemplate :=
  { index := ts
    valid := fun t => ∃ refs, References env ts.contains t refs
    calls := fun t n => Mentions env ts t n ∧ n ∈ ts
    supplies := fun t n => Mentions env ts t n ∧ n ∉ ts }

def Exported (ts : Table) (pub : Visible) (n : String) := n ∈ ts ∧ n ∈ pub
abbrev FromPublic (env : TypeEnv) (ts : Table) (pub : Visible) :=
  Reach (openSchemes env ts) (Exported ts pub)
abbrev Helpers (env : TypeEnv) (ts : Table) (pub : Visible) :=
  Supplied (openSchemes env ts) (FromPublic env ts pub)

theorem public_names (ts : Table) (pub : Visible) (k : String) :
    k ∈ publicRoots ts pub ↔ Exported ts pub k := by
  unfold publicRoots Exported
  simp only [List.mem_filterMap, Prod.exists, Std.HashMap.mem_toList_iff_getElem?_eq_some,
    ← Std.HashSet.mem_iff_contains]
  constructor
  · rintro ⟨n,t,hit,h⟩
    split at h <;> cases h
    have mem : ts[k]?.isSome := by simp [hit]
    exact ⟨by simpa using mem,by assumption⟩
  · rintro ⟨has,vis⟩
    have mem : ts[k]?.isSome := by simpa using has
    obtain ⟨t,ok⟩ := Option.isSome_iff_exists.mp mem
    exact ⟨k,t,ok,by simp [vis]⟩

private abbrev Batch := List String × Visible
private def distribute (ts : Table) : Batch → String → Batch := fun (todo,roots) n =>
  if ts.contains n then (n::todo,roots) else (todo,roots.insert n)

private theorem distribution (ts : Table) (refs : Array String) (start : Batch) (k : String) :
    (k ∈ (refs.foldl (distribute ts) start).1 ↔ k ∈ start.1 ∨ k ∈ refs ∧ k ∈ ts) ∧
    (k ∈ (refs.foldl (distribute ts) start).2 ↔ k ∈ start.2 ∨ k ∈ refs ∧ k ∉ ts) := by
  have each (items : List String) (start : Batch) :
      (k ∈ (items.foldl (distribute ts) start).1 ↔ k ∈ start.1 ∨ k ∈ items ∧ k ∈ ts) ∧
      (k ∈ (items.foldl (distribute ts) start).2 ↔ k ∈ start.2 ∨ k ∈ items ∧ k ∉ ts) := by
    induction items generalizing start with
    | nil => simp
    | cons n rest ih =>
      rw [List.foldl_cons,(ih _).1,(ih _).2]
      by_cases same : k = n
      · subst k
        by_cases mem : n ∈ ts <;> simp [distribute, ← Std.HashMap.mem_iff_contains, mem]
      · by_cases mem : n ∈ ts <;>
          simp [distribute, ← Std.HashMap.mem_iff_contains, mem, same, Ne.symm same,Std.HashSet.mem_insert]
  simpa using each refs.toList start

private theorem public_step (env : TypeEnv) (ts : Table) : Accepts (openSchemes env ts) (publicStep env ts) := by
  intro t todo roots
  unfold publicStep
  cases test : Elaboration.Templates.calls env t ts.contains with
  | error e =>
    rintro ⟨refs,read⟩
    have eq := (calls_iff ..).mpr read
    rw [test] at eq; cases eq
  | ok refs =>
    have read := (calls_iff ..).mp test
    refine ⟨⟨refs,read⟩,?_⟩
    change Extended _ _ _ _ (refs.foldl (distribute ts) (todo,roots))
    simp only [Extended,openSchemes,mentions_iff read]
    exact ⟨fun k => (distribution ts refs (todo,roots) k).1,fun k => (distribution ts refs (todo,roots) k).2⟩

theorem public_iff (env : TypeEnv) (fs : Array CheckedFunction) (ts : Table) (pub : Visible) :
    checkPublicPure env fs ts pub = .ok () ↔
      Legal (openSchemes env ts) (FromPublic env ts pub) ∧ Pure env fs (Helpers env ts pub) := by
  have h := decides (openSchemes env ts) (publicStep env ts) (public_step env ts)
    (publicRoots ts pub) (Exported ts pub) (public_names ts pub)
  unfold checkPublicPure
  rw [bind_ok]
  simp only [checked_iff]
  constructor
  · rintro ⟨out,done_,pure_⟩
    obtain ⟨legal,names⟩ := h.yields done_
    rw [predicate names] at pure_
    exact ⟨legal,pure_⟩
  · rintro ⟨legal,pure_⟩
    obtain ⟨out,done_⟩ := h.accepts.mpr legal
    refine ⟨out,done_,?_⟩
    rw [predicate (h.yields done_).2]
    exact pure_

theorem from_public (h : FromPublic env ts pub k) : k ∈ ts := by
  cases h with
  | root seed _ => exact seed.1
  | follow _ _ member _ => exact member.2

theorem collected_body {k : String} (ok : Elaboration.Templates.collect src initial pub = .ok ts) (env : TypeEnv)
    (mem : ts[k]? = some t) : ∃ refs, References env ts.contains t refs := by
  obtain ⟨⟨_,valid⟩,eq⟩ := (Lexical.collect_iff ..).mp ok
  rw [← eq] at valid
  obtain ⟨_,⟨fn,xs,tokens,head,block,body,_⟩,_⟩ := (valid k t mem).2
  exact ⟨_,fn,xs,tokens,head,block,body,rfl⟩

theorem collected_iff (ok : Elaboration.Templates.collect src initial pub = .ok ts)
    (env : TypeEnv) (fs : Array CheckedFunction) :
    checkPublicPure env fs ts pub = .ok () ↔ Pure env fs (Helpers env ts pub) := by
  rw [public_iff,and_iff_right]
  intro k path
  have mem : ts[k]?.isSome := by simpa using from_public path
  obtain ⟨t,hit⟩ := Option.isSome_iff_exists.mp mem
  exact ⟨t,hit,collected_body ok env hit⟩

end ViveProofs.Inference.Templates.Purity
