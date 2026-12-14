-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Cases

namespace Vive.Core.Reference.Library.Adapter

/-- Keep every worker slot and report success as (0, 0) or refusal
    as (1, 0). Both replies take the caller's success exit. -/
def Call.tagged (c : Call) : Call :=
  {c with args:=c.args ++ #[none,none],ok:=true,out:=c.out ++ #[word (if c.ok then 0 else 1),word 0]}

def Pattern.tagged (t : Pattern W V) : Pattern W V :=
  {t with args:=t.args ++ #[.vacant,.vacant],ok:=true,out:=t.out ++ #[.word (.lit (if t.ok then 0 else 1)),.word (.lit 0)]}

theorem Pattern.taggedEval (t : Pattern W V) (env : Env W V) :
    t.tagged.eval env = (t.eval env).tagged := by
  simp only [tagged,Call.tagged,eval,Env.slots,Array.map_append]
  rfl

def Cases.tagged? [DecidableEq W] [DecidableEq V] (c : Cases spec K W V p) (q : CheckedProc) :
    Option (Implementation (Call.tagged ∘ spec) p q) :=
  let cfg := c.family
  cfg.inspect? Call.tagged (fun b => some ⟨(cfg.pattern b).tagged,fun _ => Pattern.taggedEval ..⟩) q

end Vive.Core.Reference.Library.Adapter
