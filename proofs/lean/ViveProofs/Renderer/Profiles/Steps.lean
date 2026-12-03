-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Foreign.Program

/-! Classification of a physical C step according to its current
    statement and symbol resolution. -/
namespace ViveProofs.Renderer.Profiles
open Vive.C.Scalar
open Foreign (Query BlockEffect)
variable {cur : Exit} {site : Invocation}

theorem return_ (site : w.fetch cur.label = some (.ret flag)) :
    Foreign.effect xs w cur parents = .pure (Program.finish flag cur.store parents) := by
  cases parents <;> simp [Foreign.effect,Program.step,site,Program.finish]

theorem internal (site_ : w.fetch cur.label = some (.call site)) (found : Worker.resolve xs site.symbol = some child) :
    Foreign.effect xs w cur parents = .pure (Program.enter xs site w cur.store parents) := by
  simp only [Foreign.effect,Program.step,site_,Foreign.offer,found]
  cases Program.enter xs site w cur.store parents <;> simp [guard,found] ; rfl

def invoke (xs : List String) (w : Worker B) (s : Invocation) (store : Store) (parents : List (Program.Saved B)) :
    BlockEffect (Program.State B) :=
  match Foreign.resolve xs s.symbol with
  | none => .pure .undefined
  | some f =>
    match s.enter f.params (fun _ => none) w.address store with
    | none => .pure .undefined
    | some ps =>
      match f.request ps with
      | none => .pure .undefined
      | some req => .query ⟨req.symbol,req.arguments,fun r => Foreign.commit w s store parents (req.release r) r.ok⟩

theorem external {read : Worker.Resolver} (site_ : w.fetch cur.label = some (.call site)) (found : read site.symbol = none) :
    Foreign.effect xs w cur parents ops read = invoke xs w site cur.store parents := by
  simp only [Foreign.effect,Program.step,Program.enter,Program.enterWith,site_,Foreign.offer,found,invoke]
  simp only [bind,Option.bind,found,guard,Option.isNone_none,↓reduceIte,pure]
  cases Foreign.resolve xs site.symbol with
  | none => rfl
  | some f =>
    simp only []
    cases site.enter f.params (fun _ => none) w.address cur.store with
    | none => rfl
    | some s => simp only []; cases f.request s <;> rfl

def progressed (w : Worker) (ps : List Program.Saved) (next : Option Exit) : BlockEffect :=
  .pure (match next with | none => .undefined | some s => .running w s ps)

theorem transfer_ (site : w.fetch cur.label = some (.transfer f)) :
    Foreign.effect xs w cur ps = progressed w ps (f.exec w.address cur.store) := by
  simp only [Foreign.effect,Program.step,Foreign.offer,site,progressed]
  cases f.exec w.address cur.store <;> rfl

theorem missing (no : w.fetch cur.label = none) : Foreign.effect xs w cur ps = .pure .undefined := by
  simp [Foreign.effect,Foreign.offer,Program.step,no]

end ViveProofs.Renderer.Profiles
