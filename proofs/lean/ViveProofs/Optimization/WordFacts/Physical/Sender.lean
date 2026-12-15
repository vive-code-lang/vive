-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Intervals.Expansion

namespace ViveProofs.Optimization.WordFacts.Physical
open Vive.Core SSA SSA.WordFacts

open Reference
open Vive.Compiler.Optimization.Intervals (Row Holds choose atPC)
open ViveProofs.Optimization.Intervals (across across_sound)

private def initial (c : Context) : Row :=
  c.formals.toList.zipIdx.filterMap (fun (v,i) => v.map (fun n => ⟨i,literal n,true⟩))

private theorem started (entry : Admits c s) : Holds (initial c) s := by
  intro fact mem x read_
  obtain ⟨⟨v,i⟩,loc,hit⟩ := List.mem_filterMap.mp mem
  obtain ⟨n,rfl,rfl⟩ := Option.map_eq_some.mp hit
  have gave : c.formals[i]?.join = some n := by
    have h := List.mem_zipIdx_iff_getElem?.mp loc
    simp only [Array.getElem?_toList] at h
    rw [h]; rfl
  rw [entry _ _ _ gave (read_.2 rfl)]
  exact exact_value n

def confirms (row : Row) (d : Need) := match d.claim with
  | .equal a b => choose row .eq a b == some true
  | _ => false

private theorem affirmed (known : Holds fs s) (h : confirms fs d) : d.holds c s := by
  obtain ⟨pc,claim⟩ := d
  cases claim <;> try contradiction
  intro x y left right
  have got := known.choose (beq_iff_eq.mp h) left right
  simpa [IR.Cmp.eval] using got

abbrev Queries := Nat → List Need
def remaining (table : Thunk (Option Vive.Compiler.Optimization.Intervals.Table)) (extras : Queries) (pc : Nat) :=
  (extras pc).filter fun d => !(atPC table.get pc).all (confirms · d)

def outputs (p : Checked) (c : Context) := across p c.p (initial c)

structure Sender (p : Checked) (plan : CallFrame.Plan) (c : Context) (extras : Queries) extends Identity c plan where
  provides : ∀ {policy grant start_ pc s}, Admits c start_ → Provider.History p policy grant c.p start_ pc s →
    Vive.Analysis.Visit (Step plan c.p) start_ pc s → Present c pc s (extras pc)

private def basic (cert : Identity c plan more_) : Identity c plan :=
  {path := cert.path, needs := cert.needs, roots := cert.roots, extra := by simp, from_ := cert.from_}

/-- Reuse the sparse identity proof when it covers every call. For
remaining cases, follow the exact argument intervals into callees
and project their return facts back onto the caller's homes. -/
def sender (p : Checked) (plan : CallFrame.Plan) (c : Context) (extras : Queries) : Except String (Sender p plan c extras) := do
  if let .ok cert := inspect plan c extras then
    return ⟨basic cert,fun init _ trace => cert.extras init trace⟩
  let table := Thunk.mk fun _ => outputs p c
  let cert ← inspect plan c (remaining table extras)
  return ⟨basic cert,by
    intro policy grant start_ pc s init path trace d mem pos
    obtain ⟨row,hit,valid⟩ := across_sound p path (started init)
    change atPC table.get pc = some row at hit
    by_cases ok : confirms row d
    · exact affirmed valid ok
    exact cert.extras init trace d (List.mem_filter.mpr ⟨mem,by simp [hit,ok]⟩) pos⟩

end ViveProofs.Optimization.WordFacts.Physical
