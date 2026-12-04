-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Accept

/-! Source registration reserves the worker name before erasing the
    header into its shared solver signature. A collision is reported
    at the second declaration. -/
namespace ViveProofs.Inference.Headers
open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open Std (HashMap)

def Unclaimed (q : Problem) (w : Work) := w.decl.name.text ∉ q.signatures

private def install (w : Work) : Solve Unit := do
  let f ← Elaboration.formals w
  modify fun q => {q with signatures := q.signatures.insert w.decl.name.text f}

private theorem admission (q : Problem) (w : Work) :
    registerWork w q = if q.signatures.contains w.decl.name.text then
      atSite w.decl.name.toSite "S_DUPLICATE" "duplicate callable declaration" {q with path := w.path}
    else install w {q with path := w.path} := by
  change (if q.signatures.contains w.decl.name.text then
      (atSite w.decl.name.toSite "S_DUPLICATE" "duplicate callable declaration" >>= fun _ : Unit => install w)
    else install w) {q with path := w.path} = _
  split <;> rfl

theorem duplicate (occupied : w.decl.name.text ∈ q.signatures) : Pass.finish (registerWork w) q =
    failAt w.path w.decl.name.toSite "S_DUPLICATE" "duplicate callable declaration" := by
  unfold Pass.finish
  rw [admission,if_pos (HashMap.mem_iff_contains.mp occupied)]
  rfl

theorem register_steps {w : Work} : Reads (registerWork w) q x z ↔ Unclaimed q w ∧
    ∃ f t, Reads (Elaboration.formals w) {q with path := w.path} f t ∧
      z = {t with signatures := t.signatures.insert w.decl.name.text f} := by
  cases x
  unfold Reads
  rw [admission]
  unfold Unclaimed
  rw [HashMap.mem_iff_contains]
  split
  · rename_i no
    simp [no]; intro impossible; contradiction
  · rename_i yes
    simp only [yes, Bool.false_eq_true,not_false_eq_true,true_and]
    change Reads ((Elaboration.formals w) >>= _) {q with path := w.path} () z ↔ _
    rw [reads_bind]
    constructor
    · rintro ⟨f,t,src,put⟩
      cases put
      exact ⟨f,t,src,rfl⟩
    · rintro ⟨f,t,src,rfl⟩
      exact ⟨f,t,src,rfl⟩

theorem register_insert (read : Reads (registerWork w) q x z) : ∃ f, z.signatures = q.signatures.insert w.decl.name.text f := by
  obtain ⟨_,f,v,header,rfl⟩ := register_steps.mp read
  exact ⟨f,congrArg (fun m : HashMap String Signature => m.insert w.decl.name.text f) (formals_ok header).2.signatures⟩

theorem register_can (w q) : Can (registerWork w) q ↔ Unclaimed q w ∧ Can (Elaboration.formals w) {q with path := w.path} := by
  constructor
  · rintro ⟨x,z,run⟩
    obtain ⟨fresh,f,t,read,_⟩ := register_steps.mp run
    exact ⟨fresh,f,t,read⟩
  · rintro ⟨fresh,f,t,read⟩
    exact ⟨(),_,register_steps.mpr ⟨fresh,f,t,read,rfl⟩⟩

end ViveProofs.Inference.Headers
