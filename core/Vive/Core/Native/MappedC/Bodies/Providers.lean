-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Group
import Vive.Core.Native.ScalarC.Hosted.Adapter
import Vive.C.Mapped.Worker.Providers

/-! Resolve an external leaf in a group with automatic structs. It
passes its scalar arguments through the same word adapter as an
ordinary scalar worker. The paired outgoing states account for both
the advertised stages and the caller's saved product cells. -/
namespace Vive.Core.Native.MappedC.Bodies.Providers
open Vive.C.Mapped
open Vive.C.Mapped.Body (Invocation)
open Vive.C.Mapped.Body.Providers (fixed parameters program)
open ScalarC.Hosted (Adapter Catalog Declared Headers)
open Vive.C (TranslationUnit)

def receiver (a : Adapter reg p texts name sym) : Receiver :=
  ⟨a.proc,parameters a.handler,fixed a.handler,fun _ => true⟩

def Ready {code : Body.Providers.Program} (decls : Option (List String)) (w : Context) (pc : Nat)
    (xs : List Nat) (site : Invocation) (ok no : Nat) (a : Adapter reg p code.definitions name site.symbol) :=
  (Body.find code.workers site.symbol).isNone ∧
    a.handler.params.all (·.ty == .u64) ∧ Declared decls a.handler ∧
      binds w (receiver a) (w.row pc) xs site ok no

instance [Decidable (Declared ds a.handler)] : Decidable (Ready (code := u) ds w pc xs site ok no a) := by
  unfold Ready; infer_instance

inductive Bound (registry : Catalog) (p : Checked) (u : Body.Providers.Program) (decls : Option (List String)) :
    Context → Nat → Instr → Body.Block → Prop where
  | adapter {site : Invocation} (a : Adapter registry p u.definitions name site.symbol)
      (valid : Ready (code := u) decls w pc xs site yes no a) :
      Bound registry p u decls w pc (.step (.call name [] xs []) yes no) (.call site)

def reader (registry : Catalog) (p : Checked) (u : Body.Providers.Program) (headers : Headers ds) :
    Extension.Reader (Bound registry p u ds) := fun w pc i b => match i,b with
  | .step (.call name [] xs []) yes no,.call site => do
    let a ← (ScalarC.Hosted.inspect registry p u.definitions name site.symbol
      ⟨u.adapters.get (·.name) site.symbol,(u.adapters.first (·.name) site.symbol).symm⟩).toOption
    letI := headers.check a.handler
    if ok : Ready (code := u) ds w pc xs site yes no a then some ⟨.adapter a ok⟩ else none
  | _,_ => none

abbrev Image (registry : Catalog) (p : Checked) (name sym : String) (u : TranslationUnit)
    (ds : Option (List String) := none) :=
  Group (unitInventory p u) (name,sym) (Bound registry p (program u) ds)

def inspect (registry : Catalog) (p : Checked) (name sym : String) (u : TranslationUnit)
    (ds : Option (List String) := none) : Result (Image registry p name sym u ds) :=
  let inv := unitInventory p u
  let code := Body.Providers.link u inv.unit
  group inv (name,sym) _ (reader registry p code ⟨_,rfl⟩)

end Vive.Core.Native.MappedC.Bodies.Providers
