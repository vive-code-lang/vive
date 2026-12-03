-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Alignment
import Vive.Compiler.Correspondence.Whole
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Failure

namespace ViveProofs.Scheduling.Lexical.Host.Owned
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical.Owned (External)

def covers (c : Alignment.Certificate p g name) := ∀ q ∈ p.procs, q.decl.name ∈ c.names
instance (c : Alignment.Certificate p g name) : Decidable (covers c) := by unfold covers; infer_instance

private theorem seen (c : Alignment.Certificate p g name) (all : covers c) (hit : Machine.findProc p k = .ok q) :
    ∃ resolved, p.findProc? k = some q ∧ g.findProc? k = some resolved ∧
      resolved.decl.nativeLeaf = q.decl.nativeLeaf ∧ Nonempty (Alignment.Certificate p g k) := by
  have found := Provider.resolved hit
  have member := List.mem_of_find?_eq_some found
  have eq : q.decl.name = k := by simpa using List.find?_some found
  have key : k ∈ c.names := eq ▸ all q member
  obtain ⟨a,b,source,physical,body⟩ := c.lookup k key
  rw [Checked.findProc?_eq] at source
  cases Option.some.inj (source.symm.trans found)
  exact ⟨b,by simpa [Checked.findProc?_eq] using found,physical,body.header.2.1.symm,⟨⟨_,key,c.lookup⟩⟩⟩

private theorem available (found : g.findProc? k = some q) : Machine.findProc g k = .ok q := by
  unfold Machine.findProc; rw [found]

private theorem external (c : Alignment.Certificate p g name) (all : covers c)
    (run : External p policy oracle k args m h ok out n z) : External g policy oracle k args m h ok out n z := by
  cases run with
  | native hit leaf ran =>
    obtain ⟨q,_,found,interface,_⟩ := seen c all hit
    exact .native (available found) (interface.trans leaf) ran
  | worker hit local_ body =>
    obtain ⟨q,src,dst,leaf,⟨pair⟩⟩ := seen c all hit
    obtain ⟨stop,result,same⟩ := pair.run src dst (by simpa using local_) body
    cases stop <;> cases same
    exact .worker (available dst) (by rw [leaf]; exact local_) result

/-- The raw calls embedded in an owned value protocol can use
    the independently expanded original workers. The certified
    alignments preserve their complete replies and final states. -/
theorem external_eq {v : Selection.Validation src linked graph names root} (c : Whole.Certificate cat v) (left : covers c.forward) (right : covers c.backward) :
    External c.meaning policy oracle = External graph policy oracle := by
  funext k xs m h ok out n z
  exact propext ⟨external c.forward left,external c.backward right⟩

open Lexical.Owned.Exact (Failed)

private theorem failed (c : Alignment.Certificate p g name) (all : covers c) (diag : Diagnostics.Located p g)
    (hit : Failed p policy oracle key args m h msg n z) : Failed g policy oracle key args m h msg n z := by
  obtain ⟨_,orig,local_,exec⟩ := hit
  obtain ⟨q,src,dst,leaf,⟨pair⟩⟩ := seen c all orig
  exact ⟨q,available dst,leaf.trans local_,diag.execution pair src dst local_ exec⟩

/-- Expanded and selected providers agree on the diagnostic
    and the complete state after a faulting invocation. -/
theorem failed_eq {v : Selection.Validation src linked graph names root} (c : Whole.Certificate cat v)
    (left : covers c.forward) (right : covers c.backward) (sites : Diagnostics.Certificate c) :
    Failed c.meaning policy oracle = Failed graph policy oracle := by
  funext k xs m h msg n z
  exact propext ⟨failed c.forward left sites.forward,failed c.backward right sites.backward⟩

end ViveProofs.Scheduling.Lexical.Host.Owned
