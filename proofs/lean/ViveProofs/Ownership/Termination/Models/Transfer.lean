-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Models.Ordinary
import Vive.Core.Reference.Library.WordVector.Transfer.Reader
import Vive.Compiler.Correspondence.Equality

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
open Transfer (Label Input Mark State obj)

abbrev Request := Transfer.Request .append

def spec (r : Request) : Adapter.Call :=
  ⟨#[some r.dest.owner,some r.source.owner],r.mem,r.policy,r.units,r.ok,
    #[some r.joined.owner,some r.remainder.owner],r.final⟩

private def pattern (s : Label) : Pattern Mark (Payload Mark State) where
  args := #[obj .target,obj .source]
  ok := if s.ready then s.acquired else true
  out :=
    let dst := if s.ready then if s.acquired then obj .joined else obj .reserved else obj .target
    #[dst,if s.ready && s.acquired then obj .kept else obj .source]
  final := if s.ready then 1 else 0

private theorem meaning (s : Label) (x : Input .append s) : (pattern s).eval (Transfer.env x) = spec x.val := by
  simp only [spec,Transfer.Request.final,Transfer.Request.remainder,Transfer.Request.joined,Transfer.Request.ok,x.ready,x.ok]
  rcases s with ⟨_ | _,_ | _⟩ <;> rfl

def cases_ (g : Checked) : Cases spec Label Mark (Payload Mark State) g where
  all := (Transfer.cases_ g .append).all
  covers := (Transfer.cases_ g .append).covers
  classify := Transfer.label
  world _ := Transfer.env
  pattern := pattern
  meaning := meaning
  reader := (Transfer.cases_ g .append).reader

def check (g : Checked) (q : CheckedProc) := (cases_ g).certify? q

end Append

end ViveProofs.Ownership.Termination.Models
