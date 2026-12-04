-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Regions

/-! A successful transfer carries a nonzero label and its live value
    packet. A loop head admits a packet invariant and a natural rank.
    A transfer to a fault label ends its recurrent path. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
namespace Segments
abbrev Steps := Array (Option Scalar)

def Jump (expr : Scalar) (s : Scope) (dst : Nat) (args : Packet) :=
  ∃ tag log, (expr.value s).Run log (some (tag::args)) ∧ tag.toNat = dst+1

theorem segment (h : (Labels.segment n expr s).Run tr (.inl cursor)) :
    ∃ args, cursor.2 = Labels.scope args ∧ Jump expr s cursor.1 args := by
  rcases (Computation.run_handle ..).mp h with ⟨_|(_|⟨tag,ws⟩),ran,eq⟩|⟨_,_,eq⟩ <;> try contradiction
  simp only [Labels.route] at eq
  split at eq
  · cases eq
  · rename_i ne
    cases dst : Labels.target n tag <;> rw [dst] at eq
    · cases eq
    · simp only [Labels.target] at dst
      split at dst <;> cases dst
      cases eq
      refine ⟨ws,rfl,tag,tr,ran,?_⟩
      have : tag.toNat ≠ 0 := by intro zero; exact ne (UInt64.toNat_inj.mp zero)
      change tag.toNat = (tag.toNat-1)+1
      omega

def inactive (steps : Steps) (n : Nat) := (steps[n]?.join).isNone

private theorem inactive_iff {i : Fin steps.size} : inactive steps i ↔ steps[i] = none := by
  simp [inactive,Option.join]

structure Head (first : Scalar) (steps : Steps) (i : Nat) (body : Scalar) where
  invariant : Packet → Prop
  rank : Packet → Nat
  entry : ∀ {s args}, Jump first s i args → invariant args
  next : ∀ {a j b}, invariant a → Jump body (Labels.scope a) j b →
    inactive steps j ∨ j = i ∧ invariant b ∧ rank b < rank a

private theorem dead {steps : Steps} {x : Labels.Cursor steps.size} (h : steps[x.1] = none) : Acc (Recurs (Labels.pass steps)) x := by
  constructor
  rintro _ ⟨_,r⟩
  rw [Labels.pass,h] at r
  exact r.elim

private theorem ordered {steps : Steps} {i : Fin steps.size} {loop : Scalar}
    (h : steps[i] = some loop) (head : Head first steps i loop) {ws} (valid : head.invariant ws) :
    Acc (Recurs (Labels.pass steps)) (i,Labels.scope ws) := by
  induction ws using (measure head.rank).wf.induction with
  | h args ih =>
    constructor
    rintro ⟨target,t⟩ ⟨tr,step⟩
    rw [Labels.pass,h] at step
    obtain ⟨out,rfl,jump⟩ := segment step
    rcases head.next valid jump with stop|⟨same,ok,lower⟩
    · exact dead (inactive_iff.mp stop)
    · cases Fin.ext same
      exact ih _ lower ok

theorem cycle {steps : Steps} (all : ∀ (i : Fin steps.size) body, steps[i] = some body → Nonempty (Head first steps i body)) :
    LabelOrder first steps := by
  rintro s tr ⟨i,scope⟩ run
  cases h : steps[i] with
  | none => exact dead h
  | some body =>
    obtain ⟨head⟩ := all i body h
    obtain ⟨args,rfl,jump⟩ := segment run
    exact ordered h head (head.entry jump)

end Segments

end Termination

end Vive.Compiler.Correspondence.Lexical
