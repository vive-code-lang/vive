-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Ambient.Resume
import ViveProofs.Renderer.Views.Foreign.Match

/-! Handler correspondence pairs every permitted numerical response
    with a source response at the identical final host state.
    The same correspondence applies to each ordinary data call. -/
namespace ViveProofs.Renderer.Views.Ambient
open Vive Core Core.Reference Native.ViewC.Ambient
open Native.ViewC.Foreign (Catalog)
open C.Views.Ambient (effect numerical provider parameters cells values Services)
open Group (Current Stack Related)
variable {p : Checked} {root symbol : String} {u : C.TranslationUnit} {reg : Catalog}
variable {rule : Native.ViewC.Group.ExternalRule p u.definitions} {im : Native.ViewC.Group.Image p root symbol u .entire rule}
variable {notes : Core.Typing.Notes} {policy : RunPolicy} {scope : Interleaving.Addresses}
  {m before : Memory} {f : Native.ViewC.Group.Member p u.definitions} {start s : Slots}
  {pc : Nat} {c : C.Views.Slots} {loc : String} {ks : List Machine.Continuation} {ls : List C.Views.Program.Saved}
variable (typed : Core.Typing.WellTyped p root notes)
variable (cur : Current im notes policy scope m f start pc s c loc)
  (stack : Stack im notes policy scope m f start ks ls) (bounds : Interleaving.Confined scope before m)

variable {q : CheckedProc} {xs : List Nat} {ws : List CallWindow} {y z : Nat}
  (b : Binding f loc q xs ws y z)
  (site : f.proc.code[pc]? = some (.step (.call q.decl.name [] xs ws) y z))

variable {parents : List (Nat × ByteView)} (opened : prepareCall s xs ws = .ok (some (passed b s,parents)))
open Hosted (Matched pure_match)
open C.Scalar.Foreign (Step BlockEffect)

include typed cur stack bounds b site in
private theorem numeric (env : Services σ) (st : σ) :
    Matched (Src p policy reg env ⟨f.proc,pc,s⟩ ks m st)
      (Step env.host (effect u.definitions f.worker ⟨loc,c,m.regions⟩ ls) st)
      (Related im notes policy scope before) := by
  have wins := Group.windows typed cur.typed site
  rcases Group.preflight b.plan cur.storage wins with ⟨reject,fail⟩ | ⟨allow,checks,ps,opened⟩
  · obtain ⟨_,_,ran,entered,rel⟩ := Group.refusal typed b.plan site b.found cur stack bounds reject fail
    refine pure_match ran ?_ rel
    simp [effect,numerical,C.Views.Foreign.effect,C.Views.Foreign.pending,b.found,b.unresolved,reject,guard,
      C.Views.Program.advance,C.Views.Program.ordinary,entered,provider]
    rfl
  · have init := inputs typed cur b site opened
    obtain ⟨vals,actual,held,_⟩ := Group.gather b.plan cur.pins init wins checks cur.storage
    let a := b.adapter.leaf
    have submitted := requested (ls := ls) b allow actual
    have leafInputs : FrameOccupancy.Composition.Inputs p.records a.proc.decl (passed b s) := by rw [b.adapter.same]; exact init
    have ready := supplied a leafInputs held
    have match_ := Renderer.Floating.Hosted.numeric_session (env := Renderer.Floating.Hosted.Environment.fromNumeric env.numeric)
      (mem := m) (st := st) a ready
    constructor
    · intro next final src
      obtain ⟨out,run,rfl⟩ := (source_step b site opened env).mp src
      obtain ⟨result,done,post⟩ := match_.forward run
      exact ⟨_,.query (r := C.Views.Ambient.Output.numeric out.ok result) submitted done,
        resume typed cur stack bounds b site opened post⟩
    · intro target final dst
      rw [submitted] at dst
      cases dst with
      | pure bad => cases bad
      | @query _ answer _ req run =>
        cases BlockEffect.query.inj req
        cases answer with
        | external val => contradiction
        | numeric ok store =>
          obtain ⟨out,source,rfl,post⟩ := match_.reverse run
          exact ⟨_,(source_step b site opened env).mpr ⟨out,source,rfl⟩,resume typed cur stack bounds b site opened post⟩

include typed cur stack bounds site in
theorem matchCall (bound : Bound reg u.declarations f loc q xs ws y z)
    (env : Services σ) (sup : Native.ViewC.Foreign.Supplies reg env.external) :
    Matched (Src p policy reg env ⟨f.proc,pc,s⟩ ks m st)
      (Step env.host (effect u.definitions f.worker ⟨loc,c,m.regions⟩ ls) st)
      (Related im notes policy scope before) := by
  cases bound with
  | numeric b => exact numeric typed cur stack bounds b site env st
  | data a missing =>
    have src {next final} : Src p policy reg env ⟨f.proc,pc,s⟩ ks m st next final ↔
        Foreign.Src p policy reg env.external ⟨f.proc,pc,s⟩ ks m st next final :=
      Hosted.same_service site a.adapter.selected a.adapter.external rfl
    have target {next final} : Step env.host (effect u.definitions f.worker ⟨loc,c,m.regions⟩ ls) st next final ↔
        Step env.external (C.Views.Foreign.effect u.definitions f.worker ⟨loc,c,m.regions⟩ ls) st next final := by
      rw [delegated a missing]
      exact data_step env
    have one := Foreign.matchCall (st := st) typed cur stack bounds a site sup
    constructor
    · intro next final h
      obtain ⟨x,ran,rest⟩ := one.forward (src.mp h)
      exact ⟨x,target.mpr ran,rest⟩
    · intro next final h
      obtain ⟨x,ran,rest⟩ := one.reverse (target.mp h)
      exact ⟨x,src.mpr ran,rest⟩

end ViveProofs.Renderer.Views.Ambient
