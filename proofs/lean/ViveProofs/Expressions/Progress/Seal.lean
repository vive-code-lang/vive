-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Progress.Relink
import Vive.Core.Reference.Provider.Prefix
import Vive.Core.SSA.Build

/-! Replace native workers in a proof graph by an immediate fault.
    Ordinary steps carry over literally. Reaching a prepared native
    invocation would then yield a finite fault in the proof graph. -/
namespace ViveProofs.Expressions.Progress
open Vive.Core Reference Vive.Compiler.Correspondence
private def sealWorker (q : CheckedProc) :=
  if q.decl.nativeLeaf.isSome then CheckedProc.ofCode {q.decl with nativeLeaf := none} #[.fault] else q

private def localGraph (p : Checked) := {p with procs := p.procs.map sealWorker}

private theorem sealedName (q : CheckedProc) : (sealWorker q).decl.name = q.decl.name := by
  unfold sealWorker
  split <;> rfl

private theorem sealed_find (found : Machine.findProc p key = .ok q) :
    Machine.findProc (localGraph p) key = .ok (sealWorker q) := by
  have find : (localGraph p).findProc? key = (p.findProc? key).map sealWorker := by
    simp only [Checked.findProc?_eq,localGraph,List.find?_map,Function.comp_def,sealedName]
  simp only [Machine.findProc,find]
  cases h : p.findProc? key <;> simp [-Checked.findProc?_eq,Machine.findProc,h] at found
  cases found
  rfl

private theorem extendsSeal (p : Checked) : Extends p (localGraph p) :=
  ⟨fun hit local_ => by simpa [sealWorker,local_] using sealed_find hit⟩

theorem Extends.ordinary (ok : Extends p q) (ran : Machine.advance p policy f ks m = .ok out) :
    Machine.advance q policy f ks m = .ok out := by
  simp only [Machine.advance] at *
  split at ran <;> try contradiction
  split at ran <;> try exact ran
  rename_i name ts args windows yes no _
  cases h : prepareCall f.slots args windows <;> simp [h,bind,Except.bind] at ran ⊢
  rename_i opt
  cases opt <;> try exact ran
  cases callee : Machine.findProc p name <;> simp [callee] at ran
  rename_i v
  cases n : v.decl.nativeLeaf <;> simp [n] at ran
  simpa [ok.retains callee n,n] using ran

def Waiting (p : Checked) (f : Machine.Frame) :=
  ∃ name ts args ws y n values parents q leaf, f.proc.code[f.pc]? = some (.step (.call name ts args ws) y n) ∧
    prepareCall f.slots args ws = .ok (some (values,parents)) ∧ Machine.findProc p name = .ok q ∧ q.decl.nativeLeaf = some leaf

private abbrev crash (p : Checked) (policy : RunPolicy) (f : Machine.Frame) (ks : List Machine.Continuation) (m : Memory) :=
  ∃ msg final, Provider.Execution p policy Provider.closed f ks m () (.fault msg) final ()

private theorem atFault (fetch : f.proc.code[f.pc]? = some .fault) : crash p policy f ks m := by
  have step : ∃ msg final, Machine.advance p policy f ks m = .ok (.stop (.fault msg) final) :=
    ⟨_,_,by rw [Machine.advance,fetch]; rfl⟩
  obtain ⟨msg,z,t⟩ := step
  exact ⟨msg,z,.stop (.ordinary t)⟩

private theorem before (t : Machine.advance p policy f ks m = .ok (.next g ls s)) (fail : crash p policy g ls s) :
    crash p policy f ks m := by
  obtain ⟨_,_,bad⟩ := fail
  exact ⟨_,_,.next (.ordinary t) bad⟩

private theorem sealedFault (w : Waiting p f) : crash (localGraph p) policy f ks m := by
  obtain ⟨name,ts,args,ws,y,n,actual,parents,q,leaf,site,prep,found,native⟩ := w
  let next := Machine.frame (sealWorker q) actual
  let k := Machine.Continuation.mk {f with slots := moveArgs f.slots args} args parents y n
  have no : (sealWorker q).decl.nativeLeaf = none := by simp [sealWorker,native]; rfl
  have stmt : next.proc.code[next.pc]? = some .fault := by simp [next,Machine.frame,sealWorker,native]; rfl
  have step : Machine.advance (localGraph p) policy f ks m = .ok (.next next (k::ks) m) := by
    simp [Machine.advance,site,prep,bind,Except.bind,sealed_find found,no,next,k,pure,Except.pure]
  exact before step (atFault stmt)

private theorem toFault (path : Provider.Prefix p policy oracle q args m h f ks mem host)
    (bad : crash (localGraph p) policy f ks mem) : crash (localGraph p) policy (Machine.frame q args) [] m := by
  induction path with
  | begin => exact bad
  | next _ step ih =>
    cases step with
    | ordinary ran => exact ih (before ((extendsSeal p).ordinary ran) bad)
    | foreign reply =>
      cases reply with
      | dispatch site prep found native _ => exact ih (sealedFault ⟨_,_,_,_,_,_,_,_,_,_,site,prep,found,native⟩)

open Lexical (resultWidth)
open Lexical.Borrowed (callArgs Certificate)

theorem no_request {nominal : Bool} (c : Certificate src p name target denials false nominal format)
    (input : Lexical.Borrowed.aligned c.entry.proc xs) (domains : c.entry.profile.accepts xs)
    (path : Provider.Prefix p policy oracle c.entry.proc (callArgs xs (resultWidth c.entry.proc)) m h f ks mem host) :
    ¬Waiting p f := by
  intro pending
  obtain ⟨_,_,bad⟩ := toFault path (sealedFault pending)
  let cert := transfer c (extendsSeal p)
  let member := cert.entry.serial policy
  have width : resultWidth c.entry.proc = member.profile.width := c.entry.valid.abi.width
  rw [width] at bad
  obtain ⟨_,_,_,_,err,_⟩ := member.given_backward (oracle := Provider.closed) (cert.closed.serial policy) rfl domains input bad
  cases err

end ViveProofs.Expressions.Progress
