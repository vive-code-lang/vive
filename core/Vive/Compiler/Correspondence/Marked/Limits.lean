-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Placement

/-! Earlier guards may justify a word operation in a recurrent scope.
A proposed upper bound is checked at the first entry and at every
backedge before it can be assumed in the next phase. -/
namespace Vive.Compiler.Correspondence.Marked
open Core Reference

abbrev Limits := List (Nat × UInt64)

private def compare (a : Atom) (max_ : UInt64) := Test.mk .le a (.literal max_)

def Limits.facts (cs : Limits) : Facts := cs.map (fun (i,v) => (compare (.input i) v,true))

def Limits.meet (cs : Limits) (slots : Slots) := Holds ⟨slots,[]⟩ cs.facts

theorem Limits.start (known : Limits.meet cs slots) (calls : List Exchange) :
    Holds ⟨slots,calls⟩ cs.facts := by
  intro t mem
  obtain ⟨⟨i,v⟩,_,rfl⟩ := List.mem_map.mp mem
  exact known _ mem

def Limits.checked (cs : Limits) (regs : Registers) (facts : Facts) :=
  cs.all fun (i,v) => (compare regs[i]! v).known facts == some true

theorem Limits.sound (proved : Limits.checked cs regs fs) (agree : Agrees env regs slots) (known : Holds env fs) :
    cs.meet slots := by
  intro t mem
  obtain ⟨⟨i,v⟩,here,rfl⟩ := List.mem_map.mp mem
  have hit := eq_of_beq (List.all_eq_true.mp proved _ here)
  have ans := Test.known_sound known hit
  simpa [compare,Test.value,Atom.word?,Atom.value,agree.value] using ans

def Limits.propose (regs : Registers) (fs : Facts) (ps : List Placement) : Limits := Id.run do
  let mut caps := []
  for p in ps do
    let .home i := p | continue
    for (t,yes) in fs do
      if !yes then continue
      let ⟨.le,x,.literal v⟩ := t | continue
      if x = regs[i]! && !(x matches .literal _) then caps := (i,v) :: caps
  return caps.eraseDups

end Vive.Compiler.Correspondence.Marked
