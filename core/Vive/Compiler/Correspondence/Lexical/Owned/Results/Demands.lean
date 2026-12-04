-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Declaration
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Replay

/-!
# Payloads under the replies of a particular execution

The result proof needs a declaration's reply contract only for
the opaque requests appearing in the invocation tree. Replay
the same tree with the relation of replies satisfying that
contract, then apply the checked source theorem.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results

open Core.Reference (Value Slots)
open Marked (Tape Atom Test Exchange Protocol Target Observation)
open Lexical (Domain)
open Exact (Signature Contracts)

def promised (rules : Rules) (own : Nominal) : Supply σ :=
  fun name _ _ _ bit out _ _ => rules.after own name bit out

theorem obeyed : Supplied p (promised rules own : Supply σ) rules own :=
  fun _ _ reply => reply

namespace Selection
variable (c : Selection p names name) {source : Supply σ}

def obligations (θ : Nominal) (ds : List (Exact.Demand σ)) := Exact.Meets (promised (expected c.mode p names) θ) ds

theorem received (run : Exact.ProducesTree p source name args m h ok out n k tree)
    (actual : c.obligations θ (tree.demands ⟨name,args,m,h,ok,out,n,k⟩)) :
    Exact.Produces p (promised (expected c.mode p names) θ) name args m h ok out n k :=
  Exact.produces_recorded.mp ⟨tree,run.replay_iff.mpr actual⟩

theorem payload_of_replies (run : Exact.ProducesTree p source name args m h true out n k tree)
    (args_ : c.proof.inputs θ args) (actual : c.obligations θ (tree.demands ⟨name,args,m,h,true,out,n,k⟩)) :
    c.proof.accepts θ out :=
  c.payload args_ (obeyed (σ := σ)) (c.received run actual)

theorem packet_of_replies (run : Exact.ProducesTree p source name args m h true out n k tree)
    (args_ : c.proof.inputs θ args) (actual : c.obligations θ (tree.demands ⟨name,args,m,h,true,out,n,k⟩))
    (copy : c.copyable) :
    ∃ ws, out.toList.drop (p.contracts name).first = ws.map wrapped ∧
      Lexical.Results.Holds (Lexical.Shape.read c.proof.src.types c.proof.src.fn.result) ws :=
  c.packet copy args_ (obeyed (σ := σ)) (c.received run actual)

end Selection

end Vive.Compiler.Correspondence.Lexical.Owned.Results
