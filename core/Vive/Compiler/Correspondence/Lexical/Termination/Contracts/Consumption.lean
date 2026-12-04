-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Contracts.Packets

/-! A source helper either rejects its input or consumes a bounded
    number of units from its second argument. Enumerating the
    possible returned lengths preserves their relation to the
    original room in the calling segment. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
namespace Contracts
open Symbolic

namespace Consumption

def bounded (room n : UInt64) :=
  n.toNat ≤ 8 ∧ n.toNat ≤ room.toNat ∧ (n.toNat = 0 → room.toNat = 0)

inductive Answer (room : UInt64) : Packet → Prop where
  | failed : Answer room (0::tail)
  | read (ok : bounded room n) : Answer room (1::a::b::n::tail)

def spec (xs ws : Packet) := Answer (lane xs 1) ws

private def failed := fields [num 0] .any
private def used (n : UInt64) := fields [num 1,none,none,num n] .any

private def limit (room : Term) (n : UInt64) : Test :=
  if n.toNat=0 then ⟨.equal,room,.lit 0⟩ else ⟨.atMost,.lit n,room⟩

private def possible (room : Term) : Cases Form :=
  ([],failed) :: (List.range 9).map (fun i => ([limit room i.toUInt64],used i.toUInt64))

private theorem covers (known : room.eval v = r) (h : Answer r ws) :
    Possible v (possible room) (fun q => q.Fits v ws) := by
  cases h with
  | failed => exact ⟨[],failed,.head _,by simp [Holds,Tests.hold],.cons (Word.term rfl) .any⟩
  | @read n _ _ _ valid =>
    have lt := valid.1
    have eq : n.toNat.toUInt64=n := by simp
    refine ⟨[limit room n],used n,.tail _ (List.mem_map.mpr ⟨n.toNat,List.mem_range.mpr (by omega),by rw [eq]⟩),?_,?_⟩
    · rintro t hit
      cases List.mem_singleton.mp hit
      unfold limit
      split
      · change (room.eval v).toNat=0
        rw [known]
        exact valid.2.2 ‹_›
      · change n.toNat ≤ (room.eval v).toNat
        rw [known]
        exact valid.2.1
    · exact .cons (Word.term rfl) (.cons Word.any (.cons Word.any (.cons (Word.term rfl) .any)))

def service : Supplier where
  spec := spec
  responses p := (p.cell 1).elim (unit .any) possible
  covers := by
    intro v p args ws fit ok
    cases cell : p.cell 1 with
    | none => exact Possible.unit .any
    | some t =>
      apply covers _ ok
      rw [lane,fit.value cell]
      rfl

end Consumption

private def excluded : Test → Bool
  | ⟨r,.lit a,.lit b⟩ => !decide (r.holds a.toNat b.toNat)
  | _ => false

private theorem possible {t : Test} (h : t.holds v) : excluded t = false := by
  unfold excluded
  split
  · simp [Test.holds,Term.eval] at h ⊢
    assumption
  · rfl

def reachable (c : Certificate P) : Certificate P := fun b =>
  if h : b.1.any excluded then
    some ⟨fun hold _ => by
      obtain ⟨t,ok,ex⟩ := List.any_eq_true.mp h
      rw [possible (hold t ok)] at ex
      cases ex⟩
  else c b

end Contracts

end Termination

end Vive.Compiler.Correspondence.Lexical
