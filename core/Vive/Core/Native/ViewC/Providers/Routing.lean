-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Provider.Program
import Vive.Core.Native.ViewC.Group.Image
import Vive.Core.Native.ScalarC.Hosted.Adapter

/-! Check a word provider reached from a byte worker. The C
    argument slots coincide with the Core actuals. Each addressed
    object is unique and each unaddressed actual is a value input. -/
namespace Vive.Core.Native.ViewC.Providers
open C.Views.Call (Route Site)
open ScalarC.Hosted (Port Ports Catalog ports Adapter Prototype)
open Group (Member)
variable {p : Checked} {texts : List String}

def writtenRoute (rs : List Route) (i : Nat) := rs.zipIdx.find? fun (r,_) => r.slot == i && r.writes

def Copies (n : Nat) (rs : List Route) (ps : Ports) (pair : Route × Nat) :=
  let (r,j) := pair
  r.window.isNone ∧ r.slot < n ∧
    (if r.writes then writtenRoute rs r.slot = some (r,j) else writtenRoute rs r.slot = none ∧ (ps[j]?).any Port.initial)

instance : Decidable (Copies n rs ps pair) := by cases pair; unfold Copies; infer_instance

def Routes (n : Nat) (rs : List Route) (ids : List Nat) (ps : Ports) :=
  rs.map Route.slot = ids ∧ rs.length = ps.length ∧ ∀ pair ∈ rs.zipIdx, Copies n rs ps pair

instance : Decidable (Routes n rs ids ps) := by unfold Routes; infer_instance

structure Binding (registry : Catalog) (decls : List String) (f : Member p texts) (loc : String)
    (q : CheckedProc) (xs : List Nat) (y n : Nat) where
  site : Site
  found : f.worker.fetch loc = some (.call site)
  pending : C.Views.Provider.pending texts f.worker loc = some site
  adapter : Adapter registry p texts q.decl.name site.symbol
  prototype : Prototype decls adapter.handler
  routes : List Route
  placed : site.routes f.worker.vars (C.Views.Provider.parameters adapter.handler) = some routes
  copies : Routes f.worker.vars.length routes xs (ports adapter.proc.decl)
  yes : C.Views.Control.Attached f.worker site.yes y
  no : C.Views.Control.Attached f.worker site.no n

abbrev rule (registry : Catalog) (ds : List String) : Group.ExternalRule p texts :=
  fun f loc q xs ws y n => ws = [] ∧ Nonempty (Binding registry ds f loc q xs y n)

abbrev Index (texts ds : List String) :=
  Group.Handlers C.Scalar.Foreign.Parser.read texts (C.Scalar.Foreign.declarations ds)

private def binding (idx : Index texts ds) (registry : Catalog) (f : Member p texts) (loc : String)
    (q : CheckedProc) (xs : List Nat) (y n : Nat) : Result (Binding registry ds f loc q xs y n) :=
  match found : f.worker.fetch loc with
  | some (.call site) => do
    let a ← ScalarC.Hosted.inspect registry p texts q.decl.name site.symbol
      ⟨idx.handlers.get (·.name) site.symbol,(idx.handlers.first (·.name) site.symbol).symm⟩
    match placed : site.routes f.worker.vars (C.Views.Provider.parameters a.handler) with
    | none => throw s!"{q.decl.name}: cannot resolve the word provider arguments"
    | some routes =>
      if ok : (site.preflight.isNone && (idx.workers.get C.Views.Callable.name site.symbol).isNone) ∧
          ScalarC.Hosted.Matches idx.headers a.handler ∧
          Routes f.worker.vars.length routes xs (ports a.proc.decl) ∧
          C.Views.Control.Attached f.worker site.yes y ∧ C.Views.Control.Attached f.worker site.no n then
        have hit : C.Views.Provider.pending texts f.worker loc = some site := by
          have primary := ok.1
          rw [C.Views.Program.resolved] at primary
          simp [C.Views.Provider.pending,found,primary,guard]
        return ⟨site,found,hit,a,by simpa only [Prototype,idx.complete] using ok.2.1,
          routes,placed,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2⟩
      throw s!"{q.decl.name}: incorrect word provider invocation or return edge"
  | _ => .error s!"{q.decl.name}: missing word provider call"

abbrev Image (registry : Catalog) (p : Checked) (name sym : String) (u : C.TranslationUnit) :=
  Group.Image p name sym u .entire (rule registry u.declarations)

def calls (reg : Catalog) (idx : Index texts ds) :
    Group.ProviderReader (p := p) (texts := texts) (rule reg ds) :=
  Group.provided fun q _ f loc xs ws y n =>
    match ws with
    | [] => do
      let link ← binding idx reg f loc q xs y n
      return some ⟨rfl,⟨link⟩⟩
    | _ => .ok none

end Vive.Core.Native.ViewC.Providers
