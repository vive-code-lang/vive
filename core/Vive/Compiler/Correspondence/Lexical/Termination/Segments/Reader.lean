-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Segments.Metric

/-! Check the initial and recurrent states of each labelled source
    segment. The observed word formulas propose the invariant
    and rank. Every path to a live label must pass the proof. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
namespace Segments
open Symbolic

private def holds (m : Metric) (i j : Nat) (v : Inputs) := j = i → m.valid v

private def entry (m : Metric) (i : Nat) : Inspects (fun _ => holds m i) := fun b =>
  match head : tagged b with
  | none => none
  | some t => do
    if diff : t.toNat ≠ i+1 then
      return ⟨by
        intro v tag ws j _ shape dst h
        exact (diff ((reads head shape) ▸ (h ▸ dst))).elim⟩
    let cert ← m.begin? b
    return ⟨fun path shape _ _ => cert.down path shape⟩

private def next (m : Metric) (steps : Steps) (i : Nat) (v : Inputs) (j : Nat) (w : Inputs) :=
  m.valid v → inactive steps j ∨ j = i ∧ m.valid w ∧ m.cost w < m.cost v

private def update (m : Metric) (steps : Steps) (i : Nat) : Inspects (next m steps i) := fun b =>
  match head : tagged b with
  | none => none
  | some t => do
    if done : t.toNat = 0 then
      return ⟨fun _ fits eq => by rw [reads head fits,done] at eq; contradiction⟩
    if shut : inactive steps (t.toNat-1) then
      return ⟨fun _ fits eq _ => by rw [reads head fits] at eq; rw [eq] at shut; exact .inl shut⟩
    if self : t.toNat = i+1 then
      let proof ← m.improve? b
      return ⟨fun path fits eq ok => by
        rw [reads head fits,self] at eq
        exact .inr ⟨by omega,proof.down path fits ok⟩⟩
    none

private def width : Scalar → Nat
  | .withVar _ (.project p (.var _)) b => max (p.offset+p.shape.width) (width b)
  | _ => 0

private def proof (first : Scalar) (steps : Steps) (i : Nat) (body : Scalar) (count : Nat) (metric : Metric) :
    Option (Head first steps i body) := do
  let later ← examine (update metric steps i) body live count
  let init ← initial? (entry metric i) live first
  return {
    invariant := fun xs => metric.valid (lane xs)
    rank := fun xs => metric.cost (lane xs)
    entry := fun jump => init.down jump rfl
    next := fun valid go => by
      have used := later.down go
      rw [supplied] at used
      exact used valid
  }

private def head? (first : Scalar) (steps : Steps) (i : Nat) (body : Scalar) :=
  let count := width body
  let options := (outcomes body live count).flatMap Metric.candidates
  (Metric.stop::options.eraseDups).findSome? (proof first steps i body count)

private def visit (first : Scalar) (steps : Steps) (i : Fin steps.size) :
    Option (PLift (∀ body, steps[i] = some body → Nonempty (Head first steps i body))) :=
  match steps[i] with
  | none => some ⟨fun _ h => by cases h⟩
  | some body => (head? first steps i body).map fun h => ⟨fun _ eq => by cases eq; exact ⟨h⟩⟩

def check (first : Scalar) (steps : Steps) : Option (PLift (LabelOrder first steps)) :=
  let find := visit first steps
  if ok : ∀ i, (find i).isSome then some ⟨cycle (fun i => ((find i).get (ok i)).down)⟩ else none

end Segments

end Termination

end Vive.Compiler.Correspondence.Lexical
