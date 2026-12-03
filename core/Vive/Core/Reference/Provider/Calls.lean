-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Simulation
import Vive.Core.Instantiation.ReachProof
import Vive.Core.Reference.Refusal

/-! Each active procedure in an actual provider prefix belongs to the
    static dependency closure. Its PC is visited by the feasible CFG
    walk. The oracle can supply arbitrary results and request statuses. -/
namespace Vive.Core.Reference.Provider.Calls

theorem name_of {p : Checked} (h : p.findProc? name = some q) : q.decl.name = name := by
  rw [Checked.findProc?_eq] at h
  simpa using List.find?_some h

theorem member_of {p : Checked} (h : p.findProc? name = some q) : q ∈ p.procs := by
  rw [Checked.findProc?_eq] at h
  exact List.mem_of_find?_eq_some h

def LocalCode (p : Checked) := ∀ q ∈ p.procs, 0 < q.code.size → q.LocalBody

def Closed (p : Checked) (accept : String → Prop) :=
  ∀ q ∈ p.procs, ∀ name ts, accept q.decl.name → q.Invokes name ts → accept name

structure Active (p : Checked) (accept : String → Prop) (q : CheckedProc) (pc : Nat) : Prop where
  member : q ∈ p.procs
  accepted : accept q.decl.name
  visited : ProcFlow.Visited q.code pc

theorem Active.enter (found : p.findProc? name = some q) (h : accept name) : Active p accept q 0 :=
  ⟨member_of found,(name_of found).symm ▸ h,.entry⟩

theorem Active.step (s : Active p accept q pc) (atPC : q.code[pc]? = some ins) (edge : dst ∈ Instr.successors ins) :
    Active p accept q dst := ⟨s.member,s.accepted,s.visited.edge atPC edge⟩

private theorem restore (s : Active p accept q pc) (atPC : q.code[pc]? = some (.step (.call name ts args ws) y z))
    (ok : Bool) : Active p accept q (if ok then y else z) := s.step atPC (by
  cases ok
  · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  · exact List.mem_cons_self ..)

theorem Active.invokes (code : LocalCode p) (s : Active p accept q pc)
    (site : q.code[pc]? = some (.step (.call name ts args ws) y z)) : q.Invokes name ts := by
  have lt := (Array.getElem?_eq_some_iff.mp site).1
  exact .inl ⟨code _ s.member (by omega),pc,_,_,_,_,s.visited,site⟩

theorem Active.target (code : LocalCode p) (cl : Closed p accept) (s : Active p accept q pc)
    (site : q.code[pc]? = some (.step (.call name ts args ws) y z)) : accept name :=
  cl _ s.member _ _ s.accepted (s.invokes code site)

private theorem follows (code : LocalCode p) (cl : Closed p accept) :
    Simulation p policy (fun _ _ _ _ => True) (fun q _ pc _ => Active p accept q pc) where
  jump s site := s.step site (List.mem_cons_self ..)
  op s site ran := s.step site (runOp_successor ran)
  preflight s site _ := restore s site false
  call s site _ found _ := by
    rw [← Checked.findProc?_eq] at found
    exact ⟨.enter found (s.target code cl site),fun ok _ _ => restore s site ok⟩
  foreign s site _ _ _ _ := restore s site _

theorem active (code : LocalCode p) (cl : Closed p accept) (found : p.findProc? root = some q)
    (start : accept root) (path : Prefix p policy oracle q args m h f stack mem k) : Active p accept f.proc f.pc := by
  obtain ⟨_,current⟩ := (follows code cl).prefix_ (fun _ _ _ _ _ _ _ _ _ _ _ => trivial) (Active.enter found start) path
  exact current

/-- A call at any live PC, including an external invocation, has the
    exact name and type arguments collected by the static call reader. -/
theorem reached_call (code : LocalCode p) (found : p.findProc? root = some q)
    (path : Prefix p policy oracle q args m h f stack mem k)
    (site : f.proc.code[f.pc]? = some (.step (.call name ts ids windows) y z))
    (inventory : f.proc.callSites = .ok xs) : (name,ts) ∈ xs := by
  have any : Closed p (fun _ => True) := fun _ _ _ _ _ _ => True.intro
  exact (CheckedProc.callSites_iff inventory).mpr ((active code any found True.intro path).invokes code site)

end Vive.Core.Reference.Provider.Calls
