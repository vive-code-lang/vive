-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Models.Ordinary
import ViveProofs.Libraries.Authored.Catalog.Vector

/-!
# Raw vector transfer with preflight reservation

The existing library model checks each ordinary invocation
from reservation through ordered moves. Here the argument
and return templates are those of the supplied worker used
by a lexical request. The representation is a word vector
whose length fits its word-representable capacity.
-/
namespace ViveProofs.Ownership.Termination.Models
open Vive.Core Reference

open Library Library.Adapter Library.WordVector

namespace Append

abbrev Request := Transfer.Request .append

def spec (r : Request) : Adapter.Call :=
  ⟨#[some r.dest.owner,some r.source.owner],r.mem,r.policy,r.units,r.ok,
    #[some r.joined.owner,some r.remainder.owner],r.final⟩

private theorem projected (r : Request) :
    (ViveProofs.Libraries.Authored.Catalog.scalar 2).spec Transfer.Request.spec r = spec r := by
  simp only [Layout.spec,Function.comp_apply,Transfer.Request.spec,Transfer.Request.output,spec]
  cases r.ok <;> rfl

def check (g : Checked) (q : CheckedProc) : Option (Implementation spec g q) := do
  let method := ViveProofs.Libraries.Authored.Catalog.Vector.append
  let proved ← method.read? g q
  let model : Implementation ((ViveProofs.Libraries.Authored.Catalog.scalar 2).spec (Transfer.Request.spec (q := .append))) g q := proved
  return ⟨model.cost,fun r => by simpa only [projected] using model.executes r⟩

end Append

end ViveProofs.Ownership.Termination.Models
