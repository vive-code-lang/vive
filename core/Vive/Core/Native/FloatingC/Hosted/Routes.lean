-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Group.Budget
import Vive.Core.Native.FloatingC.Ambient.Catalog
import Vive.C.Floating.Hosted.Program

/-!
# Ambient call routes in a typed mixed worker

Every open call at a listed source program counter has either
the usual ordinary child or a terminal ambient leaf. The latter
route checks its declaration, C binding, ordered parameters,
and both return labels. The C resolver's ordinary lookup has
priority, so the numeric handler route witnesses its absence.
-/

namespace Vive.Core.Native.FloatingC.Hosted

open Group (Member Bridge)
open Flow (Request)
variable {p : Checked} {u : C.TranslationUnit} {f : Member p u}

structure Site (f : Member p u) (r : Request) where
  leaf : Ambient.Leaf p u.definitions r.name r.site.symbol
  terminal : C.Floating.Program.resolve u.definitions r.site.symbol = none

abbrev Site.wiring (s : Site f r) : Wiring.Layout :=
  ⟨f.worker.vars,f.worker.address,r.args,r.site,s.leaf.handler.params,s.leaf.proc.decl⟩

abbrev resume (call : Request) (ok : Bool) := if ok then call.yes else call.no

abbrev Labeled (f : Member p u) (r : Request) (ok : Bool) :=
  r.site.exit ok = C.label (resume r ok) ∧ resume r ok ∈ f.pcs

abbrev Site.Valid (s : Site f r) :=
  s.wiring.Connected (fun _ => True) ∧ s.leaf.proc.decl.fixedExit s.leaf.proc.code = false ∧
    Labeled f r true ∧ Labeled f r false

theorem Site.Valid.label {s : Site f r} (h : s.Valid) (ok : Bool) : Labeled f r ok :=
  match ok with | true => h.2.2.1 | false => h.2.2.2

abbrev Connects : Group.Links p u := fun members claims caller pc =>
  ∀ r, caller.request pc = some r →
    (∃ child ∈ members, (Bridge.mk caller pc r child).Valid claims) ∨ (∃ s : Site caller r, s.Valid)

abbrev Image (p : Checked) (name symbol : String) (u : C.TranslationUnit) := Group.Image p name symbol u Connects

end Vive.Core.Native.FloatingC.Hosted
