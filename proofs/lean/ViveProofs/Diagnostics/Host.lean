-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.HostEntry
import ViveProofs.Diagnostics.Scheduled
import ViveProofs.Diagnostics.Sites.FaultRow

/-! VC-018. The public runner uses the checked host specialization and
    passes its fault text through to the scalar command. -/
namespace ViveProofs.Diagnostics
open Vive.Core Reference

def ExplainedCall (c : Report files root) (inputs : List HostInput) (policy : RunPolicy) (msg : String) :=
  ∃ proc args initial final, c.graph.findProc? root = some proc ∧
    HostEntry.Initial c.graph proc.decl inputs args initial ∧
    Explained c policy Provider.closed args initial () msg final ()

private theorem concrete (run : runHostObserved input root inputs fuel policy = .ok (report, regions))
    (message : report.fault = some msg) :
    ∃ g proc args initial final, lowerKeys input root = .ok g ∧ g.declineAssembly.findProc? root = some proc ∧
      HostEntry.Initial g.declineAssembly proc.decl inputs args initial ∧
      Scheduler.callable g.declineAssembly proc args policy fuel initial = .ok (.fault msg,final) := by
  obtain ⟨graph,proc,prep,args,initial,stop,final,bound,call,seen⟩ := HostEntry.observed_iff.mp run
  obtain ⟨other,lower,rfl⟩ := prep.specialized
  rw [seen.fault_iff.mp message] at call
  exact ⟨_,_,_,_,_,lower,prep.resolved,bound,call⟩

/-- Provenance of an observed fault independent of a source certificate.
    The resolver decoded the exact fault row in the rechecked body.
    The corresponding activation is present in the actual run. -/
structure HostSite (input : Checked) (root : String) (inputs : List HostInput) (fuel : Nat)
    (policy : RunPolicy) (msg : String) where
  specialized : Checked
  lower : lowerKeys input root = .ok specialized
  proc : CheckedProc
  entry : specialized.declineAssembly.findProc? root = some proc
  args : Slots
  initial : Memory
  final : Memory
  supplied : HostEntry.Initial specialized.declineAssembly proc.decl inputs args initial
  run : Scheduler.callable specialized.declineAssembly proc args policy fuel initial = .ok (.fault msg,final)
  frame : Machine.Frame
  found : specialized.declineAssembly.findProc? frame.proc.decl.name = some frame.proc
  site : frame.proc.code[frame.pc]? = some .fault
  visit : FaultVisit specialized.declineAssembly proc args policy fuel initial final msg frame
  row : Sites.FaultRow input root frame.proc frame.pc
  message : msg = s!"{row.line.location}: fault in procedure '{frame.proc.decl.sourceName}'"

/-- Every fault in a successful public host report identifies its
    visited worker, resolver PC and actual `fault` source row, with
    the complete message rendered at that row’s location. -/
theorem hostSite (run : runHostObserved input root inputs fuel policy = .ok (report, regions))
    (message : report.fault = some msg) : Nonempty (HostSite input root inputs fuel policy msg) := by
  obtain ⟨g,proc,args,initial,final,lower,entry,bound,call⟩ := concrete run message
  obtain ⟨f,found,site,rendered,visit⟩ := callableSite entry call
  have member : f.proc ∈ g.declineAssembly.procs := by
    rw [Checked.findProc?_eq] at found
    exact List.mem_of_find?_eq_some found
  obtain ⟨w⟩ := Sites.faultRow lower member site
  refine ⟨⟨g,lower,proc,entry,args,initial,final,bound,call,f,found,site,visit,w,?_⟩⟩
  simpa [siteAt,Site.message,w.current] using rendered

private theorem bound (c : Report files root)
    (run : runHostObserved c.input root inputs fuel policy = .ok (report, regions))
    (message : report.fault = some msg) :
    ∃ proc args initial final, c.graph.findProc? root = some proc ∧
      HostEntry.Initial c.graph proc.decl inputs args initial ∧
      Scheduler.callable c.graph proc args policy fuel initial = .ok (.fault msg,final) := by
  obtain ⟨g,proc,args,initial,final,lower,found,bound,call⟩ := concrete run message
  cases Except.ok.inj (lower.symm.trans c.host)
  exact ⟨_,_,_,_,found,bound,call⟩

/-- In a serial run, the matched original procedure follows the same
    calling chain to its authored fault as the selected procedure. -/
theorem Report.hostFault (c : Report files root) (serial : c.graph.procs.any Capabilities.usesSchedule = false)
    (run : runHostObserved c.input root inputs fuel policy = .ok (report, regions))
    (message : report.fault = some msg) : ExplainedCall c inputs policy msg := by
  obtain ⟨_,_,_,_,found,initial,call⟩ := bound c run message
  exact ⟨_,_,_,_,found,initial,c.callable found serial call⟩

def SourceCall (c : Report files root) (inputs : List HostInput) (policy : RunPolicy) (fuel : Nat) (msg : String) :=
  ∃ proc args initial final f, c.graph.findProc? root = some proc ∧
    HostEntry.Initial c.graph proc.decl inputs args initial ∧
    Scheduler.callable c.graph proc args policy fuel initial = .ok (.fault msg,final) ∧
    Issuer c f msg ∧ Issue c proc args policy fuel initial final msg f

/-- Both callable execution strategies report the exact diagnostic of
    the identified issuing frame at an authored source operation. -/
theorem Report.hostOrigin (c : Report files root)
    (run : runHostObserved c.input root inputs fuel policy = .ok (report, regions))
    (message : report.fault = some msg) : SourceCall c inputs policy fuel msg := by
  obtain ⟨_,_,_,_,found,initial,call⟩ := bound c run message
  obtain ⟨f,site,trace⟩ := c.callableOrigin found call
  exact ⟨_,_,_,_,f,found,initial,call,site,trace⟩

private theorem seen {input : Checked}
    (run : runWordsObserved input root xs fuel policy = .ok report) :
    ∃ regions, runHostObserved input root (xs.map HostInput.word) fuel policy = .ok (report,regions) := by
  unfold runWordsObserved at run
  obtain ⟨_,_,run⟩ := Result.bind_ok run
  obtain ⟨_,_,run⟩ := Result.bind_ok run
  dsimp only at run
  split at run <;> try contradiction
  simp only [pure_bind] at run
  obtain ⟨⟨r,regions⟩,found,eq⟩ := Result.bind_ok run
  cases eq
  exact ⟨regions,found⟩

/-- The scalar command reissues the exact message from its checked
    fault row through the ordinary error channel. -/
theorem wordSite (run : runWordsObserved input root xs fuel = .ok report) (message : report.fault = some msg) :
    runWords input root xs fuel = .error msg ∧ Nonempty (HostSite input root (xs.map HostInput.word) fuel {} msg) := by
  obtain ⟨_,actual⟩ := seen run
  exact ⟨by simp [runWords,run,RunReport.returned,message,bind,Except.bind,throw],hostSite actual message⟩

/-- A scalar invocation forwards the reported fault verbatim to its caller. -/
theorem Report.words (c : Report files root) (serial : c.graph.procs.any Capabilities.usesSchedule = false)
    (run : runWordsObserved c.input root xs fuel = .ok report) (message : report.fault = some msg) :
    runWords c.input root xs fuel = .error msg ∧ ExplainedCall c (xs.map HostInput.word) {} msg := by
  obtain ⟨_,actual⟩ := seen run
  exact ⟨by simp [runWords,run,RunReport.returned,message,bind,Except.bind,throw],
    c.hostFault serial actual message⟩

theorem Report.wordOrigin (c : Report files root)
    (run : runWordsObserved c.input root xs fuel = .ok report) (message : report.fault = some msg) :
    runWords c.input root xs fuel = .error msg ∧ SourceCall c (xs.map HostInput.word) {} fuel msg := by
  obtain ⟨_,actual⟩ := seen run
  exact ⟨by simp [runWords,run,RunReport.returned,message,bind,Except.bind,throw],
    c.hostOrigin actual message⟩

end ViveProofs.Diagnostics
