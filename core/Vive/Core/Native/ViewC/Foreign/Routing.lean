-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Foreign.Program
import Vive.Core.Native.ViewC.Foreign.Contract
import Vive.Core.Native.ViewC.Group.Image
import Vive.Core.Native.ScalarC.Hosted.Adapter

/-! The typed external adapter has the exact parameter and
    prototype modes, input order and output copies of its
    declaration. An ordinary route plan checks each whole or
    windowed actual and both caller continuations. -/
namespace Vive.Core.Native.ViewC.Foreign
open C.Views.Call (Site)
open C.Views.Foreign (Handler)
open Group (Member Endpoint Bridge)
variable {p : Checked} {texts : List String}

abbrev shape (h : Handler) (d : Proc) :=
  h.params.map (fun v => some v.mode.kind) = (profile d).kinds ∧ ScalarC.Hosted.Signature h.body (profile d).modes

structure Adapter (reg : Catalog) (ds : List String) (p : Checked) (texts : List String) (q : CheckedProc) (sym : String) where
  selected : p.findProc? q.decl.name = some q
  handler : Handler
  resolved : C.Views.Foreign.resolve texts sym = some handler
  prototype : C.Views.Foreign.declaration ds handler.body.symbol = some handler.types
  external : q.decl.nativeLeaf = some (.external handler.body.symbol)
  registered : reg handler.body.symbol = some (profile q.decl)
  direct : Direct q.decl
  fit : shape handler q.decl
  wide : C.Views.Wide handler.params

abbrev Adapter.endpoint (a : Adapter reg ds p texts q sym) : Endpoint p :=
  ⟨(q.decl.name,sym),q,a.selected,[],a.handler.params,[],by
    simpa [profile] using (congrArg List.length a.fit.1).symm⟩

structure Binding (reg : Catalog) (ds : List String) (f : Member p texts) (loc : String)
    (q : CheckedProc) (xs : List Nat) (ws : List CallWindow) (y n : Nat) where
  site : Site
  found : f.worker.fetch loc = some (.call site)
  unresolved : C.Views.Program.resolve texts site.symbol = none
  adapter : Adapter reg ds p texts q site.symbol
  plan : Bridge f adapter.endpoint site xs ws y n

abbrev rule (reg : Catalog) (ds : List String) : Group.ExternalRule p texts :=
  fun f loc q xs ws y n => Nonempty (Binding reg ds f loc q xs ws y n)

abbrev Index := Group.Handlers C.Views.Foreign.Parser.read

private def adapter (idx : Index texts) (reg : Catalog) (ds : List String)
    (q : CheckedProc) (selected : p.findProc? q.decl.name = some q) (sym : String) : Result (Adapter reg ds p texts q sym) :=
  match got : idx.handlers.get (·.name) sym with
  | some h =>
    if check : C.Views.Foreign.declaration ds h.body.symbol = some h.types ∧ ScalarC.Hosted.external q h.body ∧
        reg h.body.symbol = some (profile q.decl) ∧ Direct q.decl ∧ shape h q.decl ∧ C.Views.Wide h.params then
      .ok ⟨selected,h,(idx.handlers.first (·.name) sym).symm.trans got,check.1,ScalarC.Hosted.external_eq check.2.1,
        check.2.2.1,check.2.2.2.1,check.2.2.2.2.1,check.2.2.2.2.2⟩
    else .error s!"{q.decl.name}: incompatible borrowed-byte provider adapter"
  | none => .error s!"{q.decl.name}: missing borrowed-byte provider adapter {sym}"

def binding (idx : Index texts) (reg : Catalog) (ds : List String) (f : Member p texts) (loc : String)
    (q : CheckedProc) (selected : p.findProc? q.decl.name = some q) (xs : List Nat) (ws : List CallWindow) (y n : Nat) :
    Result (Binding reg ds f loc q xs ws y n) :=
  match found : f.worker.fetch loc with
  | some (.call site) => do
    if none_ : (idx.workers.get C.Views.Callable.name site.symbol).isNone then
      let a ← adapter idx reg ds q selected site.symbol
      let plan ← Group.bridge f a.endpoint site xs ws y n
      return ⟨site,found,by simpa [C.Views.Program.resolved] using none_,a,plan⟩
    throw s!"{q.decl.name}: unexpected ordinary worker"
  | _ => .error s!"{q.decl.name}: missing borrowed-byte provider call"

abbrev Image (registry : Catalog) (p : Checked) (name sym : String) (u : C.TranslationUnit) :=
  Group.Image p name sym u .entire (rule registry u.declarations)

def inspect (registry : Catalog) (p : Checked) (name sym : String) (u : C.TranslationUnit) :
    Result (Image registry p name sym u) :=
  Group.withProviders p name sym u C.Views.Foreign.Parser.read fun idx =>
    Group.provided fun q sel f loc xs ws y n => do
      let link ← binding idx registry u.declarations f loc q sel xs ws y n
      return some ⟨⟨link⟩⟩

end Vive.Core.Native.ViewC.Foreign
