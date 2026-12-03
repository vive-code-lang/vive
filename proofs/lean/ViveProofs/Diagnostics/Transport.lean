-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Stack

/-! Specialization can split blocks and remove jumps. Transfer a particular
    reached fault through the matching PC pairs, carrying its current slots
    and the names of the suspended procedures through the two executions. -/
namespace ViveProofs.Diagnostics
open Vive.Core Reference Reference.Machine Vive.Compiler.Correspondence

private theorem skip (n : Nat)
    (run : Provider.Prefix p policy oracle root args initial start ⟨q,pc,s⟩ ks m host) :
    Provider.Prefix p policy oracle root args initial start ⟨q,Alignment.skip q n pc,s⟩ ks m host := by
  induction n generalizing pc with
  | zero => exact run
  | succ n ih =>
    simp only [Alignment.skip]
    split
    · rename_i dst hit
      exact ih (.next run (jumpStep hit))
    · exact run

def callers (ks : List Continuation) := ks.map (·.caller.proc.decl.name)

/-- A reached fault aligns with a reached fault in the same worker on
    the other side. Its call chain, active slots, both memories and
    provider states agree. Its PC may move during specialization. -/
theorem Fault.align (cert : Alignment.Certificate p q name)
    (left : p.findProc? name = some a) (right : q.findProc? name = some b)
    (local_ : a.decl.nativeLeaf = none)
    (fault : Fault p a policy oracle args initial start f ks before after final) :
    ∃ proc pc ls, Fault q b policy oracle args initial start
        ⟨proc,Alignment.head proc pc,f.slots⟩ ls before after final ∧
      proc.decl.name = f.proc.decl.name ∧ callers ls = callers ks ∧
      Alignment.Point p q f.proc proc f.pc pc := by
  have pair : Alignment.Body p q cert.names a b := by
    simpa [Alignment.Covered, -Checked.findProc?_eq, left, right] using cert.lookup name cert.rootMem
  have related : Alignment.Related p q cert.names (.next (frame a args) [] initial) (.next (frame b args) [] initial) := by
    unfold frame
    rw [←Link.entrySlots_eq pair.header.1]
    exact .next (pair.enter local_) .nil
  have rootNames : workers (.next (frame a args) [] initial) = workers (.next (frame b args) [] initial) := by
    simp only [workers,frame,proc_name left,proc_name right]
  rcases f with ⟨worker,i,s⟩
  obtain ⟨events,path⟩ := (Surface.reaches_iff (last := .next ⟨worker,i,s⟩ ks before)).mp fault.reached
  obtain ⟨_,other,joined⟩ := path.transfers cert.lookup related
  cases joined with
  | @next _ proc _ pc _ _ ls _ site stack =>
    have names := List.cons.inj (stack_eq other path rootNames.symm)
    have startAt := other.reached Provider.Prefix.begin
    have reaches := skip proc.code.size startAt
    have nonjump : ∀ dst, worker.code[i]? ≠ some (.jump dst) := by intro dst; rw [fault.instruction]; simp
    obtain ⟨end_,target,same⟩ := site.advance (oracle := oracle) (start := final) cert.lookup stack (.ordinary fault.unwound) nonjump
    cases same with
    | @stop _ result _ equal =>
      cases result with
      | returned ok slots => cases equal
      | fault why =>
        obtain ⟨hit,rfl,_⟩ := fault_step target
        cases target with
        | foreign call => cases call
        | ordinary ran =>
          exact ⟨proc,pc,_,⟨reaches,hit,ran⟩,names.1,names.2,site.reached⟩

abbrev SiteProperty := CheckedProc → Nat → CheckedProc → Nat → Prop

/-- An obligation at each pair of matching fault PCs in the selection. -/
def ForFaults (p q : Checked) (test : SiteProperty) : Prop :=
  ∀ name a b i j, p.findProc? name = some a → q.findProc? name = some b →
    Alignment.Point p q a b i j → a.code[i]? = some .fault →
    test a i b (Alignment.head b j)

/-- Recover the other execution's fault site and its checked property. -/
theorem Fault.transfer (cert : Alignment.Certificate p q name) (sites : ForFaults p q test)
    (left : p.findProc? name = some a) (right : q.findProc? name = some b)
    (local_ : a.decl.nativeLeaf = none)
    (fault : Fault p a policy oracle args initial start f ks before after final) :
    ∃ g ls, Fault q b policy oracle args initial start g ls before after final ∧
      workers (.next g ls before) = workers (.next f ks before) ∧ g.slots = f.slots ∧
      test f.proc f.pc g.proc g.pc := by
  obtain ⟨target,pc,ls,other,same,stack,pair⟩ := fault.align cert left right local_
  have found := reached_worker right other.reached
  change q.findProc? target.decl.name = some target at found
  rw [same] at found
  exact ⟨_,ls,other,by simp only [workers, same, List.cons.injEq, true_and]; exact stack,rfl,
    sites _ _ _ _ _ (reached_worker left fault.reached) found pair fault.instruction⟩

def SameLocation (a : CheckedProc) (i : Nat) (b : CheckedProc) (j : Nat) : Prop :=
  (siteAt a i).location = (siteAt b j).location

def SameSite (a : CheckedProc) (i : Nat) (b : CheckedProc) (j : Nat) :=
  (siteAt a i).procedure = (siteAt b j).procedure ∧ SameLocation a i b j

abbrev Located (p q : Checked) := ForFaults p q SameSite

/-- Preserve the exact `Machine.Stop`, including the user's fault text,
    and final memory and host. -/
theorem Located.execution (located : Located p q) (cert : Alignment.Certificate p q name)
    (left : p.findProc? name = some a) (right : q.findProc? name = some b) (local_ : a.decl.nativeLeaf = none)
    (run : Provider.Execution p policy oracle (frame a args) [] initial start out after final) :
    Provider.Execution q policy oracle (frame b args) [] initial start out after final := by
  cases out with
  | returned ok slots =>
    obtain ⟨stop,other,equal⟩ := cert.run left right local_ run
    cases stop with
    | returned _ _ => cases Option.some.inj equal; exact other
    | fault _ => cases equal
  | fault why =>
    obtain ⟨f,ks,m,fault,msg⟩ := fault_iff.mp run
    obtain ⟨g,ls,other,_,_,loc⟩ := fault.transfer cert located left right local_
    have text : why = (siteAt g.proc g.pc).message := by
      rw [msg,Site.message,Site.message,loc.1,loc.2]
    exact fault_iff.mpr ⟨_,_,_,other,text⟩

end ViveProofs.Diagnostics
