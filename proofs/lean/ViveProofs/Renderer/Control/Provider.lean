-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Control.Program
import Vive.C.Scalar.Foreign.Program

/-! Corresponding control graphs issue exactly the same foreign
    request and resume in corresponding states for every reply. -/
namespace ViveProofs.Renderer.Control
open Vive.C.Scalar Vive.C.Scalar.Control
open Vive.C.Scalar.Foreign (Query BlockEffect)

def query (q : Query) : Query := {q with resume := logical ∘ q.resume}
def convert : BlockEffect → BlockEffect
  | .pure state => .pure (logical state)
  | .query q => .query (query q)

private theorem committed (w : Worker) (site : Invocation) (s : Store) (dest : Option Store) (ok : Bool) :
    Foreign.commit (normalized w) ((mapping w).call site) s (parents.map saved) dest ok =
      logical (Foreign.commit w site s parents dest ok) := by
  cases dest <;> simp [logical,Foreign.commit,Layout.exit,restore,continuation]

private theorem absent : (Worker.resolve xs sym).isNone = (Worker.physical xs sym).isNone := by
  rw [resolved]
  cases Worker.physical xs sym <;> rfl

theorem offer (xs : List String) (w : Worker) (cur : Exit) (parents : List Program.Saved) :
    Foreign.offer xs (normalized w) ((mapping w).exit cur) (parents.map saved) =
      (Foreign.offer xs w cur parents (Worker.physical xs)).map query := by
  simp only [Foreign.offer,pc,store,lookup]
  cases w.fetch cur.label with
  | none => rfl
  | some b =>
    cases b with
    | ret | transfer => rfl
    | call site =>
      simp only [Option.map,Layout.block,bind,Option.bind,symbol,absent,entering,locations,guard]
      by_cases missing : (Worker.physical xs site.symbol).isNone
      · simp only [missing,↓reduceIte]
        cases Foreign.resolve xs site.symbol with
        | none => rfl
        | some h =>
          simp only []
          cases site.enter h.params (fun _ => none) w.address cur.store with
          | none => rfl
          | some s =>
            simp only []
            cases h.request s with
            | none => rfl
            | some r => simp [query,Function.comp_def,committed,guard,pure]
      · simp [missing]

theorem effect (xs : List String) (w : Worker) (cur : Exit) (parents : List Program.Saved) (ops : Helpers) :
    Foreign.effect xs (normalized w) ((mapping w).exit cur) (parents.map saved) ops =
      convert (Foreign.effect xs w cur parents ops (Worker.physical xs)) := by
  simp only [Foreign.effect,step,offer]
  cases Program.step xs w cur parents ops (Worker.physical xs) with
  | running | returned => rfl
  | undefined => cases Foreign.offer xs w cur parents (Worker.physical xs) <;> rfl

private theorem action (b : BlockEffect) (service : Foreign.Service σ) (st : σ) :
    (convert b).run service st = (b.run service st).map logical id := by cases b <;> rfl

theorem service (xs : List String) (provider : Foreign.Service σ) (p : Program.State × σ) (n : Nat) :
    Foreign.run xs provider n (p.map logical id) =
      (Foreign.run xs provider n p (Worker.physical xs)).map logical id := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    obtain ⟨state,s⟩ := p
    cases state with
    | undefined | returned => rfl
    | running w cur parents =>
      change Foreign.run xs provider n ((Foreign.effect xs (normalized w) ((mapping w).exit cur) (parents.map saved)).run provider s) = _
      rw [effect,action,ih]
      rfl

end ViveProofs.Renderer.Control
