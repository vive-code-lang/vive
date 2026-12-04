-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Exchange.Shape

/-! Enumerate transfers from the actual selected body, including both
continuations. Resolving a site retains every source operand position. -/
namespace Vive.Compiler.Optimization.Exchange
open Core Native

def Site.instruction (site : Site) : Instr := .step site.request.op site.yes site.no

theorem Site.read_iff (s : Site) : Site.read ins = some s ↔ ins = s.instruction := by
  constructor
  · cases ins <;> try {simp [read]}
    intro h
    obtain ⟨req,hit,rfl⟩ := Option.map_eq_some'.mp h
    rw [Request.read_iff.mp hit]
    rfl
  · intro h; subst ins
    rw [instruction,read,Request.read_iff.mpr rfl]
    cases s; rfl

theorem inventory (p : CheckedProc) : (pc,site) ∈ sites p ↔ p.code[pc]? = some site.instruction := by
  constructor
  · intro h
    obtain ⟨⟨x,k⟩,hit,row⟩ := List.mem_filterMap.mp h
    obtain ⟨s,parsed,same⟩ := Option.map_eq_some'.mp row
    cases same
    obtain ⟨_,bound,place⟩ := List.mem_zipIdx hit
    have inside : pc < p.code.size := by simpa using bound
    have found := (Site.read_iff site).mp parsed
    simpa [inside,found] using place.symm
  · intro h
    apply List.mem_filterMap.mpr
    refine ⟨(site.instruction,pc),List.mem_iff_getElem?.mpr ⟨pc,?_⟩,?_⟩
    · simp [List.getElem?_zipIdx,h]
    · change (Site.read site.instruction).map _ = _
      rw [(Site.read_iff site).mpr rfl]
      rfl

inductive Operands (e : Emitter) (pc : Nat) : Move → Storage → C.Exchange.Action → Prop where
  | swap (l : arg e a = some i) (r : arg e b = some j) (span : anchor e pc a b = some h) :
      Operands e pc (.swap a b) .vector (.swap i j h)
  | reverse (l : arg e a = some i) (r : arg e b = some j) :
      Operands e pc (.reverse a b) .vector (.reverse i j)
  | vector (l : arg e a = some i) (r : place e o = some p) :
      Operands e pc (.exchange a o) .vector (.exchange i p none)
  | fixed (l : arg e a = some i) (r : place e o = some p) :
      Operands e pc (.exchange a o) (.fixed n) (.exchange i p (some n))
  | member (l : arg e a = some i) (r : place e o = some p) :
      Operands e pc (.member a f o) .slots (.field i f p)

theorem Operands.selected (s : Move.action m e pc k = some a) : Operands e pc m k a := by
  cases m <;> cases k <;> simp [Move.action,bind,Option.bind_eq_some] at s
  case swap.vector =>
    obtain ⟨_,l,_,r,_,span,rfl⟩ := s
    exact .swap l r span
  all_goals obtain ⟨_,l,_,r,rfl⟩ := s; constructor <;> assumption

private theorem storage (h : storage? t = some (k,el)) : t = Storage.ty el k := by
  cases t <;> cases h <;> rfl

structure Selection (e : Emitter) (pc : Nat) (q : Request) (p : Plan) : Prop where
  type_ : (e.proc.decl.slots[q.store]?.map (·.ty)) = some (Storage.ty p.elem p.storage)
  base : place e q.store = some p.expected.store
  element : e.layout.ctype p.elem = p.expected.element
  action : Operands e pc q.move p.storage p.expected.action

theorem selection (h : Request.plan? q e pc = some p) : Selection e pc q p := by
  unfold Request.plan? at h
  obtain ⟨slot,stored,h⟩ := Option.bind_eq_some.mp h
  obtain ⟨⟨k,ty⟩,cls,h⟩ := Option.bind_eq_some.mp h
  obtain ⟨base,place_,h⟩ := Option.bind_eq_some.mp h
  obtain ⟨a,action,same⟩ := Option.bind_eq_some.mp h
  cases Option.some.inj same
  exact ⟨by rw [stored]; simp [storage cls],place_,rfl,Operands.selected action⟩

end Vive.Compiler.Optimization.Exchange
