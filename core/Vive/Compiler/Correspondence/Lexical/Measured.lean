-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Bank

/-! Use every earlier measurement of a named descriptor. The size
    of the same root is stable across calls and writes, so a fresh
    length word also agrees with any stored extent of that root. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference

private def agreement (root : String) (t : Term) (ms : Measures) :=
  ms.filterMap fun (name,x) => if name == root then some (Test.mk .equal t x) else none

def State.measure (s : State) (root : String) (t : Term) : State :=
  {s with sizes := (root,t)::s.sizes, facts := s.facts.includeAll (agreement root t s.sizes)}

theorem State.Valid.measure (h : State.Valid s v slots width) (see : v.roots name = some d)
    (eq : Term.eval v t = d.size.toUInt64) : (s.measure name t).Valid v slots width := by
  refine ⟨Facts.includes h.facts ?_,h.bank,h.size,List.forall_mem_cons.mpr ⟨⟨_,see,eq⟩,h.measured⟩⟩
  intro g in_
  obtain ⟨⟨n,x⟩,mem,key⟩ := List.mem_filterMap.mp in_
  simp only at key
  split at key <;> try contradiction
  rename_i same
  cases eq_of_beq same
  cases Option.some.inj key
  obtain ⟨_,g,val⟩ := h.measured _ mem
  cases Option.some.inj (g.symm.trans see)
  exact congrArg UInt64.toNat (eq.trans val.symm)

def Measures.find (name : String) (ms : Measures) : Result {t // (name,t) ∈ ms} :=
  match hit : ms.reverse.find? (fun (n,_) => n == name) with
  | none => .error s!"no measurement of '{name}'"
  | some (n,t) => .ok ⟨t,by
    have eq := List.find?_some hit
    have mem := List.mem_of_find?_eq_some hit
    cases eq_of_beq eq
    simpa using mem⟩

def State.length (s : State) (name : String) : Result {t // ∀ {v slots width b}, s.Valid v slots width →
    v.roots name = some b → Term.eval v t = b.size.toUInt64} := do
  let ⟨t,loc⟩ ← s.sizes.find name
  return ⟨t,fun h known => by
    obtain ⟨_,eq,seen⟩ := h.measured _ loc
    cases Option.some.inj (eq.symm.trans known)
    exact seen⟩

end Vive.Compiler.Correspondence.Lexical
