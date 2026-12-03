-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Foreign.Program
import ViveProofs.Renderer.Peeling.Objects

/-! The outputs of a foreign provider are staged into live word
    objects. A valid publication and the subsequent return preserve
    the types in the suspended caller's storage. -/
namespace ViveProofs.Renderer.Peeling
open Vive.C.Scalar
open Vive.C.Scalar.Foreign (Handler Query Reply)
variable {h : Handler} {q : Query} {w : Worker} {cur : Exit} {read : Worker.Resolver}

private theorem published (ret : h.finish store r = some out) : kinds out = kinds store := by
  unfold Handler.finish at ret
  split at ret <;> try contradiction
  rename_i checked
  cases ret
  funext i
  cases copy : (h.writes r.ok).lookup i with
  | none => simp [kinds,Handler.updated,copy]
  | some j =>
    obtain ⟨_,_,here,_⟩ := List.lookup_eq_some_iff.mp copy
    obtain ⟨dest,wrote⟩ := checked (i,j) (by simp [here])
    obtain ⟨_,got⟩ := Option.isSome_iff_exists.mp wrote
    cases before : store i <;> simp [before] at dest
    simp [kinds,Handler.updated,copy,got,before,dest.2]

private theorem release (request : h.request params = some req) (put : req.release r = some out) :
    kinds out = kinds params := by
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some.mp request
  cases eq
  exact published put

private theorem serve (start : Typed (.running w cur stack))
    (produced : Foreign.offer xs w cur stack read = some q) (r : Reply) : Typed (q.resume r) := by
  unfold Foreign.offer at produced
  obtain ⟨b,found,got⟩ := Option.bind_eq_some.mp produced
  cases b <;> try contradiction
  rename_i site
  obtain ⟨_,_,call⟩ := Option.bind_eq_some.mp got
  obtain ⟨h,_,input⟩ := Option.bind_eq_some.mp call
  obtain ⟨ps,arg,send⟩ := Option.bind_eq_some.mp input
  obtain ⟨request,ask,eq⟩ := Option.bind_eq_some.mp send
  cases eq
  change Typed (Foreign.commit w site cur.store stack (request.release r) r.ok)
  cases after : request.release r with
  | none => exact .intro
  | some out =>
    have ready : Corresponds site w.address cur.store (kinds out) := (release ask after).symm ▸ restorable arg
    exact value start (returned ready)

def Ready : Foreign.BlockEffect → Prop
  | .pure p => Typed p
  | .query q => ∀ r, Typed (q.resume r)

theorem ready (start : Typed (.running w cur stack)) : Ready (Foreign.effect xs w cur stack ops read) := by
  have usual := step (resolver := read) (ops := ops) (xs := xs) start
  cases h : Program.step xs w cur stack ops read <;> rw [h] at usual <;> simp only [Foreign.effect,h]
  case returned | running => exact usual
  case undefined =>
    cases got : Foreign.offer xs w cur stack read with
    | none => exact .intro
    | some q => exact serve start got

theorem supplied (allowed : Ready e) (fired : Foreign.Step host e s out f) : Typed out := by
  cases fired with
  | pure eq => rw [eq] at allowed; exact allowed
  | query eq _ => rw [eq] at allowed; exact allowed _

private theorem served (a : Foreign.BlockEffect) (h : Ready a) : Typed (a.run host s).1 := by
  cases a <;> first | exact h | exact h _

theorem replay (start : Typed state.1) : Typed (Foreign.run xs host n state read).1 := by
  induction n generalizing state with
  | zero => exact start
  | succ n ih =>
    obtain ⟨current,st⟩ := state
    cases current with
    | returned | undefined => exact start
    | running w e parents => exact ih (served _ (ready start))

end ViveProofs.Renderer.Peeling
