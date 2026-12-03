-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths.Active
import Vive.Analysis.Infinite

/-!
# Infinite search before the next lexical action

A search step consumes an earlier reply, selects a test or
crosses a loop boundary in the source protocol. Infinite search
captures a silent loop. A finite answer precludes such a stream
from the same state. The physical progress certificate supplies
a finite answer at each reached location of a certified family.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths
open Core Reference Marked

open Vive.Analysis (Infinite)

structure Search where
  loop : Option Protocol
  env : Tape
  plan : Protocol
  pending : List Exchange

inductive Silent : Search → Search → Prop where
  | call (target : reply.name = name) :
      Silent ⟨loop,env,.call name args k,reply :: tail⟩ ⟨loop,Exact.received env reply,k reply.ok,tail⟩
  | test {t : Test} (bit : t.value env = some b) :
      Silent ⟨loop,env,.test t k,rest⟩ ⟨loop,env,k b,rest⟩
  | enter : Silent ⟨loop,env,.enter xs k,rest⟩ ⟨some (round xs k),⟨capture env xs.values,[]⟩,round xs k,rest⟩
  | again : Silent ⟨some hold,env,.again bs,rest⟩ ⟨some hold,⟨capture env (nextBindings bs),[]⟩,hold,rest⟩

theorem finite_search (query : Seeks sigs sig loop env plan rest point) : ¬ Infinite Silent ⟨loop,env,plan,rest⟩ := by
  induction query with
  | request | returns =>
    intro d
    obtain ⟨_,first,_⟩ := d.tail
    cases first
  | call _ _ ih | enter _ ih | again _ ih =>
    intro d
    obtain ⟨_,first,more⟩ := d.tail
    cases first
    exact ih more
  | test pred _ ih =>
    intro d
    obtain ⟨_,first,more⟩ := d.tail
    cases first with
    | test choice =>
      cases Option.some.inj (choice.symm.trans pred)
      exact ih more

def Searching (p : Program) (a : Focus σ) :=
  ∃ plan, p.plan a.name = some plan ∧ Infinite Silent ⟨none,⟨a.args,[]⟩,plan,a.prior⟩

theorem not_searching (query : Focus.next a p point) : ¬ Searching p a := by
  rintro ⟨_,lookup,inf⟩
  obtain ⟨_,found,chosen⟩ := query
  cases Option.some.inj (lookup.symm.trans found)
  exact finite_search chosen inf

theorem Active.progress {ctx : Session g σ} (live : Active p ctx a) (family : Family p g) :
    ∃ point, (a.expose p).next p point := by
  obtain ⟨member⟩ := live.checked
  obtain ⟨_,_,_,later,boundary,_⟩ := member.approaches live.running
  exact ⟨_,boundary.next member family.aligned later⟩

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths
