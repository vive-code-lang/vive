-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Refinements.Interface
import Vive.Core.Reference.Provider.Frame

namespace ViveProofs.Packages.Refinements
open Vive.Core Vive.Compiler.Package

open SSA (Exit)
open Reference Optimization.WordFacts.Physical
open Refinement (Contracts declared)
private theorem fromParent {j : Nat} (h : Has (restoreParents parents slots) j w) : Has slots j w := by
  induction parents generalizing slots with
  | nil => exact h
  | cons pair ps ih =>
    obtain ⟨i,view⟩ := pair
    have prev : (slots.set! i (some (.byteView view)))[j]? = some (some (.word w)) :=
      has_iff.mp (ih h)
    by_cases eq : i = j
    · subst i
      have bound : j < slots.size := by simpa using (Array.getElem?_eq_some_iff.mp prev).1
      simp [bound] at prev
    · exact has_iff.mpr (by simpa [Array.set!_eq_setIfInBounds,eq] using prev)

/-- On restoration the last formal mapped to a home supplies its value.
A window parent overwrites that value only with a byte view. -/
theorem received (q : CheckedProc) (pos : args[j]? = some i) (last : i ∉ args.drop (j+1))
    (value : Has (restoreArgs (moveArgs s args) args (restoreParents parents slots)) i w) : Has slots j w := by
  rw [has_iff] at value
  have bound : i < s.size := by simpa [restoreArgs_size,moveArgs_size] using (Array.getElem?_eq_some_iff.mp value).1
  have got := Provider.resume_at ⟨q,0,s⟩ args parents 0 0 ⟨true,slots,{}⟩ pos last bound
  simp only [Provider.resume,value,Option.some.injEq,slot_eq_join] at got
  apply fromParent (parents := parents)
  rw [has_iff]
  cases hit : (restoreParents parents slots)[j]? <;> simp [hit] at got
  rw [←got]

def Issued (contracts : Contracts) (site : SSA.Site) (edge : Exit) (s : Slots) :=
  ∀ name ts args ws yes no, site.lower = .step (.call name ts args ws) yes no → edge ≠ .preflight →
    ∀ idx i r x, args[idx]? = some i → i ∉ args.drop (idx+1) →
      declared contracts name (direction (edge == .success)) idx = some r → Has s i x → Fits r x

def Movement (contracts : Contracts) (plan : CallFrame.Plan) (q : CheckedProc) (pc : Nat) (s : Slots) (dst : Nat) (t : Slots) :=
  ∃ site exit, q.graph.sites[pc]? = some site ∧ (dst,exit) ∈ successors site.lower ∧
    Transfer plan site exit s t ∧ Issued contracts site exit t

private theorem quiet (move : Optimization.WordFacts.Physical.Step plan q pc s dst t)
    (ok : ∀ name ts args ws y n, q.code[pc]? ≠ some (.step (.call name ts args ws) y n)) :
    Movement rules plan q pc s dst t := by
  obtain ⟨site,exit,hit,chosen,tx⟩ := move
  refine ⟨site,exit,hit,chosen,tx,fun name ts args ws y n ins => ?_⟩
  have called := ok name ts args ws y n
  exact (called (by rw [SSA.fetch,hit]; exact congrArg some ins)).elim

theorem Movement.plain {q : CheckedProc} (h : q.code[pc]? = some (.jump dst)) : Movement rules plan q pc s dst s :=
  quiet (jump h) (by simp [h])

theorem Movement.instruction {q : CheckedProc} (h : q.code[pc]? = some (.step op y n)) (raw : runOp policy s m op = .ok out) :
    Movement rules plan q pc s (if out.ok then y else n) out.slots := by
  apply quiet (actual h raw)
  intro name ts args ws a b eq
  cases Option.some.inj (h.symm.trans eq)
  contradiction

theorem Movement.denial {q : CheckedProc} (h : q.code[pc]? = some (.step op y n)) (test : MayDeny op) :
    Movement rules plan q pc s n s :=
  quiet (localStep (policy := {}) (.denied h test)) (by cases test <;> simp [h])

theorem Movement.protocol {q : CheckedProc} (h : q.code[pc]? = some (.step op y n)) (obs : Provider.Observed q.decl op s ok t) :
    Movement rules plan q pc s (if ok then y else n) t :=
  quiet (localStep (policy := {}) (.scheduled h obs)) (by cases obs <;> simp [h])

theorem Movement.preflight {q : CheckedProc} (h : q.code[pc]? = some (.step (.call name ts args (w :: ws)) y n)) :
    Movement rules plan q pc s n s := by
  rw [SSA.fetch] at h
  obtain ⟨site,hit,ins⟩ := Option.map_eq_some.mp h
  exact ⟨site,.preflight,hit,by simp [ins,successors,SSA.successors],
    Transfer.other ins (by simp [relevant]) (fun _ _ => rfl),fun _ _ _ _ _ _ _ no => (no rfl).elim⟩

abbrev restored (s : Slots) (args : List Nat) (parents : List (Nat × ByteView)) (slots : Slots) :=
  restoreArgs (moveArgs s args) args (restoreParents parents slots)

theorem Movement.reply {q : CheckedProc} (h : q.code[pc]? = some (.step (.call name ts args ws) y n))
    (same : ∀ i, CallFrame.keeps plan i ok (.call name ts args ws) → (restored s args parents slots)[i]? = s[i]?)
    (reply : Domain rules name (direction ok) slots) :
    Movement rules plan q pc s (if ok then y else n) (restored s args parents slots) := by
  rw [SSA.fetch] at h
  obtain ⟨site,hit,ins⟩ := Option.map_eq_some.mp h
  refine ⟨site,exitOf ok,hit,by rw [ins]; exact edges (.inr rfl),?_,?_⟩
  · apply Transfer.other ins (by simp [relevant])
    intro i test
    simp [Optimization.WordFacts.Physical.preserves,ins] at test
    exact same _ test
  · intro name' ts' args' ws' y' n' called _ idx i r x pos last source cell
    cases ins.symm.trans called
    rw [pass] at source
    exact reply.source source (received q pos last cell)

end ViveProofs.Packages.Refinements
