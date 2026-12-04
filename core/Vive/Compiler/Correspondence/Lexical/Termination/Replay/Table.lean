-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Replay.Run
import Vive.Compiler.Correspondence.Lexical.Termination.Replay.Domains

/-! A complete case table for a pure entry enumerates precisely
    its declared word packets. The interpreter proves every
    reported outcome on the actual lexical invocation. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
open SmallStep
namespace Replay
open Borrowed (Actual Actuals Definition)

def inputs (ws : Packet) : Actuals := ws.map Actual.word

@[simp] theorem projected (ws : Packet) : Borrowed.packet (inputs ws) = ws := by
  induction ws <;> simp_all [inputs,Borrowed.packet]

theorem admitted {ws : Packet} (len : ws.length=n) : (Borrowed.plain n).read (inputs ws) = some (ws,Roots.empty) := by
  subst n
  induction ws with
  | nil => rfl
  | cons x ws ih =>
    change (Borrowed.Formals.read (.word :: Borrowed.plain ws.length) (.word x :: inputs ws)) = _
    simp [Borrowed.Formals.read,ih]

theorem scalar {fs : Borrowed.Formals} (only : fs = Borrowed.plain n)
    (h : fs.read args = some (ws,roots)) : args = inputs ws := by
  subst fs
  induction n generalizing args ws with
  | zero => cases args <;> cases h; rfl
  | succ n ih =>
    simp only [Borrowed.plain,List.replicate_succ] at h
    cases args
    · cases h
    rename_i a as
    cases a
    case view => cases h
    case word w =>
      obtain ⟨⟨t,r⟩,seen,eq⟩ := Option.map_eq_some'.mp h
      cases eq
      rw [ih seen]
      rfl

abbrev Item := Packet × Answer (Option Packet)

def Checked (p : Borrowed.Program) (k : String) (cases_ : List Item) :=
  ∀ value ∈ cases_, Is (direct p) (start p k (inputs value.1)) value.2

private structure Answers (p : Borrowed.Program) (k : String) (proposals : List Packet) where
  results : List Item
  covers : results.map Prod.fst = proposals
  sound : Checked p k results

private def gather (p : Borrowed.Program) (key : String) (depth rounds : Nat) :
    (args : List Packet) → Option (Answers p key args)
  | [] => some ⟨[],rfl,by simp [Checked]⟩
  | x::xs => do
    let value ← run p rounds depth key (inputs x)
    let next ← gather p key depth rounds xs
    return ⟨(x,value.outcome)::next.results,by simp [next.covers],by
      intro y h
      rcases List.mem_cons.mp h with rfl|more
      · exact value.checked
      · exact next.sound _ more⟩

structure Table (p : Borrowed.Program) (k : String) where
  decl : Definition
  selected : p k = some decl
  words : decl.decl.params = Borrowed.plain decl.decl.inputs.width
  cases_ : List Item
  domain : ∀ ws, ws ∈ cases_.map Prod.fst ↔ decl.decl.inputs.contains ws
  sound : Checked p k cases_

def check (p : Borrowed.Program) (key : String) (depth rounds cases_ : Nat) : Option (Table p key) := do
  match hit : p key with
  | none => none
  | some d =>
    if valid : d.decl.params = Borrowed.plain d.decl.inputs.width then
      if DomainList.cardinality d.decl.inputs ≤ cases_ then
        let result ← gather p key depth rounds (DomainList.packets d.decl.inputs)
        return ⟨d,hit,valid,result.results,by simp [result.covers,DomainList.packet_mem], result.sound⟩
      else none
    else none

theorem Table.declared {words : Packet} (t : Table p k) (seen : (words,out) ∈ t.cases_) :
    (t.decl.decl.params.read (inputs words)).isSome ∧ t.decl.decl.accepts (inputs words) := by
  have ok := (t.domain words).mp (List.mem_map.mpr ⟨_,seen,rfl⟩)
  rw [t.words,admitted (Shape.size ok)]
  exact ⟨rfl,by simpa [Borrowed.Declaration.accepts] using ok⟩

theorem Table.available (t : Table p k) (ok : t.decl.decl.accepts xs) (h : (t.decl.decl.params.read xs).isSome) :
    ∃ words answer, xs = inputs words ∧ (words,answer) ∈ t.cases_ := by
  obtain ⟨⟨us,roots⟩,read⟩ := Option.isSome_iff_exists.mp h
  obtain rfl := scalar t.words read
  unfold Borrowed.Declaration.accepts at ok
  rw [projected] at ok
  obtain ⟨⟨words,answer⟩,member,eq⟩ := List.mem_map.mp ((t.domain us).mpr ok)
  cases eq
  exact ⟨_,_,rfl,member⟩

end Replay

end Termination

end Vive.Compiler.Correspondence.Lexical
