-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Ordinary.Tree
import Vive.Compiler.Correspondence.Tasks.History.Receipt
import Vive.Compiler.Correspondence.Tasks.History.Fields

namespace Vive.Compiler.Correspondence.Tasks.Ordinary
open Core Reference

open History (Stamp Returned Part Protocol Coded landed raised coded)
open Reply (Buffer Frames Edge Outcome)
open Scheduler (Activation)
open Prefix (Values Knows)
open Scheduling (Side)
open Partition (original)

abbrev Receipt (p : Checked) (v : Values) (log : List Stamp) (path : List Side) (jobs : List Worker)
    (fore : Option Worker) (outcome : Outcome) :=
  Protocol.Receipt p (roles v) log path jobs fore (jobs.map (fun _ => ())) () outcome

def Delivered (p : Checked) (v : Values) (log : List Stamp) (path : List Side) (jobs : List Worker)
    (fore : Option Worker) (buf : Buffer) (finish : Returned) :=
  Coded buf finish.slots ∧ Receipt p v log path jobs fore (buf.outcome finish.ok finish.slots)

def Opened (p : Checked) (v : Values) (log : List Stamp) (path : List Side) (job : Worker) (jobs : List Worker)
    (fore : Option Worker) (buf : Buffer) (d : Activation) (site : Parallel.Site) (finish : Returned) :=
  ∃ (edge : Edge) (frames : Frames), ∃ hs bs,
    Part p path log (.active (landed d site edge frames hs bs)) finish ∧
    (edge = .joined true true → Coded buf frames.left) ∧
    Receipt p v log path (job :: jobs) fore (edge.outcome buf job.signature frames)

variable {d : Activation} {job : Worker} {buf : Buffer}

/-- Recover a denial or an issued pair, the child snapshots and
    the ordered subtraces at the two addresses of this gate. -/
theorem Fork.opened (f : Fork p d.frame.proc d.frame.pc row job) (known : Knows v row d.frame.slots)
    (later : ∀ lb done, Part p (path ++ [.left]) log (.active (raised f.left.proc d f.site.left lb)) done →
      Delivered p v log (path ++ [.left]) jobs fore buf done)
    (free : d.held = Interleaving.noGrants) (part : Part p path log (.active d) finish) :
    Opened p v log path job jobs fore buf d f.site finish := by
  rcases part.select f.found f.left.found f.right.found f.cut f.fallible free with ⟨no,run⟩ | ⟨lb,rb,issued,run⟩
  · have name : f.right.proc.decl.name = f.site.right.name := by
      simpa using List.find?_some (Interleaving.procedure f.right.found)
    exact ⟨.denied,⟨#[],#[]⟩,d.held,d.banks,run,by simp,.unstarted f.found (name.symm.trans f.worker.1) no⟩
  · obtain ⟨l,r,hs,bs,_,first,second,merge,_,next⟩ := run.join
    obtain ⟨typed,record⟩ := later lb l first
    have who : Assigned v job (raised f.right.proc d f.site.right rb) := assigned f.worker (captured known)
    exact ⟨.joined l.ok r.ok,⟨l.slots,r.slots⟩,hs,bs,next,fun _ => typed,.forked f.found issued who first second merge record⟩

theorem Tree.delivers (tree : Tree p q row jobs fore buf) (known : Knows v row slots)
    (part : Part p path log (.active (original q slots [] bs [])) finish) :
    Delivered p v log path jobs fore buf finish := by
  induction tree generalizing slots bs path finish with
  | idle ret =>
    obtain ⟨yes,_⟩ := part.terminal rfl ret
    refine ⟨by simp [Coded,Buffer.empty],?_⟩
    rw [yes]
    exact .idle
  | foreground who =>
    exact ⟨by simp [Coded,Reply.Signature.buffer],.foreground (assigned who known) part⟩
  | @node q row job jobs fore prev size fork next outputs ih =>
    let d := original q slots [] bs []
    have start := entered (q := q) known
    have got := Fork.opened (d := d) fork start (fun _ _ r => ih (captured start) r) rfl part
    obtain ⟨edge,frames,held,bank,more,typed,receipt⟩ := got
    have count : (edge.caller d fork.site).frame.slots.size = Reply.width q := by
      rw [Reply.Edge.size]
      change (entrySlots q slots).size = _
      simp [entrySlots,Reply.width,←known.size,size]
    obtain ⟨last,out,continued,done,_,fields⟩ := Part.follow (a := d) (outputs.footer edge).property
      (Reply.assembled (v := frames) count) more
    obtain ⟨yes,same⟩ := continued.terminal rfl done
    change finish.slots = out at same
    unfold Delivered
    rw [yes,same,fields.outcome]
    exact ⟨coded fields typed,receipt⟩

end Vive.Compiler.Correspondence.Tasks.Ordinary
