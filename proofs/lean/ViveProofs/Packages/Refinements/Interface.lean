-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Refinements.Inspection

namespace ViveProofs.Packages.Refinements
open Vive.Core Vive.Compiler.Package

open Reference Refinement Optimization.WordFacts.Physical

def direction (ok : Bool) := if ok then "ok" else "err"
def Listed (rules : Contracts) (name edge : String) (r : WordContract) :=
  ∃ c, rules[name]? = some c ∧ r ∈ c.ranges ∧ r.when = edge

def Domain (rules : Contracts) (name edge : String) (s : Slots) := ∀ r, Listed rules name edge r → Bounded r (words s)
def Proper (rules : Contracts) := ∀ name edge r, Listed rules name edge r → Small r.guards ∧ Representable r

instance : Decidable (Small gs) := inferInstanceAs (Decidable (∀ g ∈ gs, g.2 < UInt64.size))
instance : Decidable (Representable r) := inferInstanceAs (Decidable (r.low < UInt64.size ∧ r.high < UInt64.size))

def proper (rules : Contracts) :=
  rules.toList.all (fun c => c.2.ranges.all (fun r => decide (Small r.guards ∧ Representable r)))

theorem proper_iff : proper rules ↔ Proper rules := by
  simp only [proper,List.all_eq_true,decide_eq_true_eq,Proper]
  constructor
  · rintro h name edge r ⟨c,hit,mem,_⟩
    exact h (name,c) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hit) r mem
  · rintro h ⟨name,c⟩ key r mem
    exact h name r.when r ⟨c,Std.HashMap.mem_toList_iff_getElem?_eq_some.mp key,mem,rfl⟩

theorem specified (get : declared rules name edge i = some r) :
    Listed rules name edge r ∧ r.slot = i ∧ r.guards = [] := by
  obtain ⟨c,hit,found⟩ := Option.bind_eq_some.mp get
  have ok := List.find?_some found
  simp only [Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at ok
  exact ⟨⟨c,hit,List.mem_of_find?_eq_some found,ok.1.2⟩,ok.1.1,ok.2⟩

theorem Domain.source (h : Domain rules name edge s) (get : declared rules name edge i = some r)
    (cell : Has s i x) : Fits r x := by
  obtain ⟨listed,rfl,unconditional⟩ := specified get
  exact h r listed (by simp [Active,unconditional]) x (gets.mpr cell)

variable {q : CheckedProc} (ok : Proper rules) (h : Property q rules pc)
    (frame : AtFrame (context q) pc s) (src : Sources q rules pc s)
    (visit : Vive.Analysis.Visit (RawStep q policy) initial pc s)
include ok h frame src visit

theorem borrowed (site : q.code[pc]? = some (.step (.call name ts ids ws) y n))
    (prepared : prepareCall s ids ws = .ok (some (a,parents))) :
    Domain rules name "entry" (entrySlots callee a) := by
  intro r listed
  obtain ⟨c,hit,mem,edge⟩ := listed
  have pass := h _ c "entry" ids site (by simp [obligations,query,hit]) r mem edge
  exact pass.bounds frame src visit (into prepared) (ok _ _ _ ⟨c,hit,mem,edge⟩).1

theorem delivered (site : q.code[pc]? = some (.ret yes)) : Domain rules q.decl.name (direction yes) s := by
  intro r listed
  obtain ⟨c,hit,mem,edge⟩ := listed
  have pass := h _ c _ (List.range q.decl.args.length) site (by simp [obligations,query,own,hit,direction]) r mem edge
  exact pass.bounds frame src visit (result q s) (ok _ _ _ ⟨c,hit,mem,edge⟩).1

end ViveProofs.Packages.Refinements
