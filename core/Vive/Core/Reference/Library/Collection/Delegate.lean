-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Reader

/-! Project an independent procedure contract into the symbolic
    frame of a verified caller. Each delegate checks the actual
    selected worker and its expected arguments at that point. -/
namespace Vive.Core.Reference.Library.Collection

namespace Delegate
open Adapter
variable {I J W V : Type} [DecidableEq W] [DecidableEq V]
def packet (env : Env W V) (input : Nat) (s : Pattern W V) (units : Nat) :=
  {s.eval env with initial:=env.memory input,units}
@[nospecialize] def service {env : World I W V} {spec : J → Call} (start : Nat) (layout : Pattern W V)
    (request : I → J) (fit : ∀ x,(spec (request x)).units≤(env x).units)
    (meaning : ∀ x,spec (request x)=packet (env x) start layout (spec (request x)).units)
    (read? : (q : CheckedProc) → Option (Implementation spec p q)) : Summarize env p :=
  fun proc args i => do
    if bound : args=layout.args ∧ i=start then
      let checked ← read? proc
      return ⟨layout.ok,layout.out,layout.final,checked.cost,false,fun x => by
        have run := checked.executes (request x)
        have enough := Returns.extend run (checked.cost.mono (fit x))
        rw [meaning] at enough
        rw [bound.1,bound.2]; exact enough,by intro h; contradiction⟩
    else none
def lift {c : Collection.Contract} (spec : I → Call) (encode : I → Collection.Input) (h : ∀ x,c.spec (encode x)=spec x)
    (p : Checked) (q : CheckedProc) : Option (Implementation spec p q) :=
  (c.certify? p q).map (fun impl => ⟨impl.cost,fun x => by rw [←h]; exact impl.executes (encode x)⟩)
end Delegate

end Vive.Core.Reference.Library.Collection
