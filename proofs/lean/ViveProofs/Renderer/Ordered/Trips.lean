-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Ordered.Trips.Execute
import ViveProofs.Renderer.Ordered.Trips.Correspondence

/-! # Trip counts in the supplied C header

    Read the offset helper, the enum and the six arms of the count
    helper. `evaluated` determines the Boolean result and the exact
    pointer write, including the final check after publication.
    For a representable trip with nonzero stride, `sourceTrip`
    identifies the admitted count with the optimizer's mathematical
    count. `visits` locates the first failing comparison. An earlier
    exit in the loop body can shorten the executed prefix. -/
namespace ViveProofs.Renderer.Ordered.Trips
open Vive.C.Scalar.Ordered Vive.C.Scalar.Ordered.Trips
open Vive.Core.Loops.Counting
variable {p : CountParams} {start first limit k : UInt64}

open Vive.Core.Loops (Trip)
variable {t : Trip}

def arguments (t : Trip) : CountParams :=
  ⟨t.step < 0,t.step.natAbs.toUInt64,t.phase < 0,t.phase.natAbs.toUInt64,t.relation,t.postTest⟩

def encodable (t : Trip) := t.phase.natAbs < 2^64 ∧ t.step.natAbs < 2^64 ∧ t.step ≠ 0

theorem describes (ok : encodable t) : Describes (arguments t) t :=
  ⟨(Runtime.restore t.phase ok.1).symm,(Runtime.restore t.step ok.2.1).symm,rfl,rfl⟩

theorem valid (ok : encodable t) : (arguments t).step ≠ 0 := by
  intro e
  have := (describes ok).step
  rw [stride,e] at this
  simp [Runtime.signed] at this
  exact ok.2.2 this

theorem linked (code : Checked header) (shape : Describes p t) (nz : p.step ≠ 0) :
    (code.run start limit p).bind admitted = t.count? start.toNat limit.toNat := by
  rw [evaluated code nz]
  exact Option.eq_of_eq_some fun _ => result_iff shape nz

theorem sourceTrip (code : Checked header) (ok : encodable t) (start limit : UInt64) :
    (code.run start limit (arguments t)).bind admitted = t.count? start.toNat limit.toNat :=
  linked code (describes ok) (valid ok)

open Vive.C.Scalar.Ordered in
theorem result_initialized (s e : UInt64) (p : CountParams) :
    let out := Vive.C.Scalar.Ordered.Trips.result s e p
    out.admitted = false ∨ ∃ k, out.value = some k := by
  unfold Vive.C.Scalar.Ordered.Trips.result
  split
  · exact .inl rfl
  · rename_i _ x _
    unfold Vive.C.Scalar.Ordered.Trips.complete
    cases Vive.C.Scalar.Ordered.Trips.candidate x e p
    · exact .inl rfl
    · simp only [Option.elim_some,Vive.C.Scalar.Ordered.Trips.finish,Vive.C.Scalar.Ordered.Trips.published]
      split
      · exact .inl rfl
      · exact .inr ⟨_,rfl⟩

private theorem success {o : Option Vive.C.Scalar.Ordered.Runtime.Outcome} :
    o.bind admitted = some k.toNat ↔ o = some ⟨true,some k⟩ := by
  cases o with
  | none => simp
  | some out =>
    rcases out with ⟨b,value⟩
    cases b <;> cases value <;> simp [admitted,UInt64.toNat_inj]

theorem accepted (code : Checked header) (shape : Describes p t) (nz : p.step ≠ 0) :
    code.run start limit p = some ⟨true,some k⟩ ↔ t.count? start.toNat limit.toNat = some k.toNat := by
  rw [←success,linked code shape nz]

theorem visits (code : Checked header) (shape : Describes p t) (nz : p.step ≠ 0)
    (hit : code.run start limit p = some ⟨true,some k⟩) :
    ∃ j, k.toNat = j + bit t.postTest ∧
      (∀ i < j, t.testHolds start.toNat limit.toNat i) ∧ ¬t.testHolds start.toNat limit.toNat j :=
  t.count_visits ((accepted code shape nz).mp hit)

end ViveProofs.Renderer.Ordered.Trips
