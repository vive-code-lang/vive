-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Profiles.Effects

/-! Both directions of finite execution with a relational provider.
    The state with an extra administrative step may be halfway
    through a matched pair. Its next step then matches directly. -/
namespace ViveProofs.Renderer.Profiles
open Vive.C.Scalar
open Foreign (Execution Host)
variable {host : Host σ} {l r : Program.State} {xs ys : List String} {rel : Relation} {out : Store → Store}

theorem toRight (proof : System rel out xs ys) (run_ : Execution xs host l start ok dest stop) (init : rel l r) :
    ∃ s, out s = dest ∧ Execution ys host r start ok s stop := by
  induction run_ generalizing r with
  | done => cases proof.inspect init;exact ⟨_,rfl,.done⟩
  | step first _ ih =>
    cases proof.inspect init with
    | @active _ _ _ w cur parents action =>
      generalize hc : Foreign.effect ys w cur parents = val at action
      cases action with
      | once direct =>
        obtain ⟨_,take,next⟩ := forward direct first
        obtain ⟨s,h,more⟩ := ih next
        exact ⟨s,h,.step (hc.symm ▸ take) more⟩
      | twice both =>
        obtain ⟨_,take,next⟩ := forward both first
        obtain ⟨s,h,more⟩ := ih next
        exact ⟨s,h,.step (.pure hc) (.step take more)⟩

private theorem reverse (proof : System rel out xs ys) (run_ : Execution ys host r start ok dest stop)
    (init : Sync rel out xs ys l r) : Execution xs host l start ok (out dest) stop := by
  induction run_ generalizing l with
  | done => cases init;exact .done
  | step first _ ih =>
    cases init with
    | active paired =>
      generalize Foreign.effect ys _ _ _ = which at first paired
      cases paired with
      | once direct =>
        obtain ⟨_,take,next⟩ := backward direct first
        exact .step take (ih (proof.inspect next))
      | twice pending =>
        cases first with
        | pure eq =>
          cases eq
          exact ih (.active (.once pending))
        | query eq _ => cases eq

theorem toLeft (proof : System rel out xs ys) (run_ : Execution ys host r start ok dest stop)
    (init : rel l r) : Execution xs host l start ok (out dest) stop :=
  reverse proof run_ (proof.inspect init)

theorem executions (proof : System rel out xs ys) (init : rel l r) :
    Execution xs host l start ok dest stop ↔ ∃ s, out s = dest ∧ Execution ys host r start ok s stop :=
  ⟨fun h => toRight proof h init,by rintro ⟨_,rfl,ran⟩; exact toLeft proof ran init⟩

end ViveProofs.Renderer.Profiles
