-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Scheduling.Admission
import ViveProofs.Scheduling.Manifest.Command
import ViveProofs.Scheduling.Lexical.Host.Guards.Linked

/-! Construct the exact worker-schedule bound for a scalar group
    and a mutable partition from the original files. Each probe
    runs one schedule per candidate admission pattern. -/
open Vive.Core Reference Interleaving
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned)
open ViveProofs.Scheduling.Admission

private def policy : RunPolicy := {admitParallel := true}

private def memory : Memory := {regions := #[⟨#[0,0,0,0,0]⟩]}

private def Guarantee (files : Vive.Source.Files) (xs : Actuals) (n : Nat) :=
  ∃ c : Files files "run", ∀ (ticks : List Nat), n ≤ ticks.length ↔
    ∀ vote, Stops (c.run Hosted.closed {} policy () xs memory vote ticks)

private instance : Decidable (aligned q xs) := by unfold aligned; infer_instance

private def prove (files : Vive.Source.Files) (args : Actuals) : Result {n // Guarantee files args n} := do
  let c ← certifyFiles files "run"
  if a : aligned c.worker args ∧ c.unrestricted then
    match h : c.horizon {} policy args memory (List.range 300) with
    | some n => return ⟨n,c,c.measured a.1 (c.any_memory (mem := memory) a.2) h⟩
    | none => throw "incomplete schedule probe"
  throw "unexpected worker signature"

run_cmd
  let samples : List (String × Actuals) := [
    ("source",[.word 1,.word 2,.word 3,.word 4]),
    ("partition",[.view (.bytes ⟨0,0,5⟩),.word 2,.word 4])]
  for (name,args) in samples do
    let files ← Vive.Source.load ("../../surface/tests/concurrency/scopes/" ++ name ++ ".vive")
    let n ← IO.ofExcept (prove files args)
    Lean.logInfo m!"{name} has an exact threshold of {n.val} turns over all admissions and schedules."

private def twoGroups : String := "
module successive;
domain Word = 0..63;
domain SpawnError = 0..0;
step(n:Word)->Word { return n+1; }
first(n:Word)->Result[Word,SpawnError] !{spawn} {
  scope a {
    x := (spawn a { return step(n); })?;
    left := step(n);
    right := await x;
    return Ok(left+right);
  }
}
second(n:Word)->Result[Word,SpawnError] !{spawn} {
  scope b {
    y := (spawn b { return step(n); })?;
    left := step(n);
    right := await y;
    return Ok(left+right);
  }
}
pub run(n:Word)->Result[Word,SpawnError] !{spawn} {
  a := first(n)?;
  return second(a);
}
"

run_cmd
  let c ← IO.ofExcept (Groups.certifyText twoGroups "run")
  if h : c.unrestricted then
    have _ : ∀ args m v final,
        Groups.Produces (Vive.Compiler.Correspondence.Lexical.resolveText twoGroups) "run" c.parents policy args m v final ↔
          HostResult (Vive.Compiler.fromSource twoGroups) "run" policy Hosted.closed {} () args m v final :=
      fun _ _ _ _ => c.results (c.valid (by simp [ViveProofs.Scheduling.Lexical.Domains]) h)
    Lean.logInfo m!"Verified lexical reports and final memory for both groups over all admissions and schedules."
  else throwError "unexpected interference requirements"

private def repeated := twoGroups ++ "
bit(n:Word)->Word !{spawn} {
  return match first(n) { Ok(x) => 1; Err(e) => 0; };
}
pub pair(n:Word)->Word !{spawn} { return bit(n)*2 + bit(n); }
"

private def expected : List (Option (List UInt64)) := [some [3],some [2],some [1],some [0]]

private def Outcomes :=
  ∀ packet, packet ∈ expected ↔ ∃ final, HostResult (Vive.Compiler.fromSource repeated) "pair"
    policy Hosted.closed {} () [.word 0] memory packet final

private def PairDeadline (n : Nat) :=
  ∃ c : Paths.Certificate (Vive.Compiler.Correspondence.Lexical.resolveText repeated) (Vive.Compiler.fromSource repeated) "pair" "pair",
    c.Deadline Hosted.closed {} policy () [.word 0] memory n

private def choices : Result {n // Outcomes ∧ PairDeadline n} := do
  let c ← Paths.certifyText repeated "pair"
  if free : c.unrestricted ∧ aligned c.worker [.word 0] then
    have valid : c.assumptions [.word 0] memory := c.groups.valid (by simp [ViveProofs.Scheduling.Lexical.Domains]) free.1
    match h : Paths.evaluate (Vive.Compiler.Correspondence.Lexical.resolveText repeated) 50 "pair" policy [.word 0] memory with
    | some replies =>
      if eq : replies.map Prod.fst = expected then
        have all : Outcomes := fun packet => by
          rw [←eq]
          exact c.packets valid h
        match sample : c.horizon {} policy [.word 0] memory (List.range 300) with
        | some n => return ⟨n,all,c,((c.measured_iff free.2 valid).mp sample).1⟩
        | none => throw "incomplete probe for two helper calls"
      throw "the repeated launch decisions produced unexpected words"
    | none => throw "the lexical groups did not finish"
  throw "unexpected interference requirements"

run_cmd
  let n ← IO.ofExcept choices
  Lean.logInfo m!"Two calls to the same helper have exactly four hosted results and a sharp deadline of {n.val} turns."

private def revisited := repeated ++ "
pub loop(n:Word)->Word !{spawn} {
  i:=Word(0);
  value:=Word(0);
  while i<n {
    value=value*2+bit(i);
    i=i+1;
  }
  return value;
}
"

private def looped := Vive.Compiler.Correspondence.Lexical.resolveText revisited

private def planned := [true,false,true]

private def Computed (packet : Option (List UInt64)) :=
  ∃ (c : Dynamic.Text revisited "loop") (ticks : List Nat) (slots : Slots) (final : Memory),
    Dynamic.History.Observed (c.engine Hosted.closed {} policy () [.word 3] memory) ticks planned (.returned packet.isSome slots) final ∧
      Vive.Compiler.Correspondence.Lexical.emitted 1 (Vive.Compiler.Correspondence.Lexical.resultWidth c.proc) packet slots

private def range_ : List (Option (List UInt64)) := (List.range 8).map fun i => some [i.toUInt64]

private def Enumerated := ∀ v, v ∈ range_ ↔
  ∃ n, HostResult (Vive.Compiler.fromSource revisited) "loop" policy Hosted.closed {} () [.word 3] memory v n

private def Limit (n : Nat) :=
  ∃ c : Dynamic.Text revisited "loop", Dynamic.Deadline.Budget (c.engine Hosted.closed {} policy () [.word 3] memory) n

private def enumerate (c : Dynamic.Text revisited "loop") (free : c.unrestricted) : Result {n // Enumerated ∧ Limit n} := do
  match read : Dynamic.Enumeration.collect looped "loop" policy [.word 3] memory 100 with
  | none => throw "the decision tree is incomplete"
  | some rows =>
    if eq : Dynamic.Enumeration.values rows = range_ then
      have all : Enumerated := fun _ => by
        rw [←eq]
        exact Dynamic.Enumeration.packets c (c.any_memory free) read
      let session := c.engine Hosted.closed {} policy () [.word 3] memory
      match time : Dynamic.Deadline.measure session (Dynamic.Deadline.cases_ rows) (List.range 500) with
      | none => throw "the scheduling probe is shorter than the deadline"
      | some k => return ⟨k,all,c,((Dynamic.Deadline.table_iff c (c.any_memory free) read).mp time).1⟩
    throw "unexpected lexical decision tree"

private def dynamic : Result {n // Computed (some [5]) ∧ Enumerated ∧ Limit n} := do
  let c ← Dynamic.certifyText revisited "loop"
  if free : c.unrestricted then
    match read : Dynamic.History.evaluate looped "loop" policy [.word 3] memory planned 100 with
    | some (_log,packet,final,[]) =>
      if eq : packet = some [5] then
        have sent : Dynamic.History.Supplied looped "loop" policy [.word 3] memory planned (some [5]) final :=
          Dynamic.History.evaluated_iff.mp ⟨_,_,eq ▸ read⟩
        have report := (Dynamic.History.reports_iff (d := Hosted.closed) (cfg := {}) (h := ()) c (c.any_memory free)).mp sent
        let all ← enumerate c free
        return ⟨all.val,by
          obtain ⟨_,ts,slots,seen_,fields,_⟩ := report
          exact ⟨⟨c,ts,slots,final,seen_,fields⟩,all.property⟩⟩
      throw "unexpected result of three launches"
    | _ => throw "expected three launch requests"
  throw "unexpected interference requirements"

run_cmd
  let bound ← IO.ofExcept dynamic
  Lean.logInfo m!"Three visits to one launch site yield exactly 0 through 7 with a sharp deadline of {bound.val} turns. Grants true, false, true yield 5."

open Vive Vive.Compiler ViveProofs.Expressions ViveProofs.Scheduling in
run_cmd
  let mod := "task_projection"
  let spec : Vive.Surface.Package.ModuleSpec := {name := mod,«interface» := some "api.vive",surface := some ["policy.vive"]}
  let r : Vive.Compiler.Package.SourceRequest :=
    { identity := mod ++ "@1"
      directory := "../../surface/tests/package-interop/task-projection"
      sources := []
      logicalModules := some [spec] }
  let t ← Packages.Text.load r
  let admitted ← Vive.Compiler.Package.admitSources r [] []
  let units := [admitted.product.image]

  let key := t.key mod "run"
  let stream ← IO.ofExcept (Manifest.streams t units key)
  if free : stream.unrestricted then
    have _ : ∀ args m packet final, t.accepts key args →
        (ViveProofs.Scheduling.Admission.Dynamic.Produces t.read key policy args m packet final ↔
          HostResult (Vive.Compiler.Package.link units) key policy Hosted.closed {} () args m packet final) :=
      fun _ _ _ _ valid => Manifest.successive stream valid (stream.workers.any_memory free)
  else throwError "unexpected input separation requirement"
  let c ← IO.ofExcept (Manifest.tasks t units key)
  if free : c.unrestricted then
    have _ : ∀ args m packet final, t.accepts key args →
        (ViveProofs.Scheduling.Admission.SourceResult t.read key policy args m packet final ↔
          HostResult (Vive.Compiler.Package.link units) key policy Hosted.closed {} () args m packet final) :=
      fun _ _ _ _ valid => Manifest.scheduled c valid (c.any_memory free)
    for name in [key,t.key mod "choose"] do
      let _ ← IO.ofExcept (Manifest.callable t units name true)
    let ranges ← IO.ofExcept (ViveProofs.Scheduling.Lexical.Host.Guards.emitted admitted key)
    let _ ← IO.ofExcept (Manifest.command t units key ranges)
    let choose := t.key mod "choose"
    let abi ← IO.ofExcept (Manifest.readInterface t units choose)
    match err : Manifest.codec abi.source choose with
    | .ok _ => throwError "the command exposed mutually exclusive result slots"
    | .error why =>
      have _ : ∀ args bounds fuel, Vive.Compiler.Package.invokeReference units choose args bounds fuel = .error why :=
        fun _ _ _ => abi.unavailable err
      Lean.logInfo m!"The manifest determines all public run results and the choose diagnostic for every command argument. {why}"
  else throwError "unexpected interference requirements"

namespace Delayed
open Dynamic.External

private def src := repeated ++ "
report(n:Word)->Result[Word,SpawnError];
pub driven(n:Word)->Result[Word,SpawnError] !{spawn} {
  flag := bit(n);
  return report(flag);
}
"

private def serviceText (entry : String) (name := "raw") (symbol := "task_probe") := s!"
private foreign trusted threadsafe nounwind proc {name} c {symbol} in n:word out?:word ok n out err n out

{entry} in n:word out?:word ok n out err n out
  call {name} n out -> yes no
yes:
  return ok
no:
  return err
end
"

private def lib := serviceText "proc report"

private def files (body : String := lib) : Result ViveProofs.Supplied.Snapshot := do
  let path := "task.vive"
  let graph := Vive.Surface.ModuleGraph.single path src (← Vive.Surface.parseModule path src)
  return .ofGraph {texts := [("library.vive",body)]} graph

private def frames : Native.ScalarC.Hosted.Catalog :=
  fun name => if name = "task_probe" || name = "peer_probe" then some [⟨true,true,true⟩,⟨false,true,true⟩] else none

private def sender : WordService.Generator Nat := fun _ args count =>
  if count < 2 then (none,count+1)
  else (some (true,fun _ => 10 + ((args[0]?).join.getD 0)),count+1)

private abbrev supplier := WordService.build frames sender

private def finalPair (v : Dynamic.External.Output Nat) := (v.1,v.2.2)
private def replies : List (List Bool × Option (List UInt64) × Nat) := [([false],some [0,10],3),([true],some [0,11],3)]

variable {σ : Type} (g : WordService.Generator σ) (start_ : σ)

private abbrev probe (s : ViveProofs.Supplied.Snapshot) (name : String) (args : Actuals) : Dynamic.External.Invocation σ :=
  ⟨ViveProofs.Expressions.Clients.program s,name,WordService.build frames g,policy,args,memory,start_⟩

private abbrev SessionAt (c : Client s name name) (args : Actuals) := c.workers.session (driver (WordService.build frames g)) {} policy args memory start_

private def AllResults (s : ViveProofs.Supplied.Snapshot) (name : String) (args : Actuals)
    (f : Dynamic.External.Output σ → α) (expected : List α) :=
  ∀ v, v ∈ expected ↔ ∃ out n k, Occurs (ViveProofs.Expressions.Clients.compiled s) name (driver (WordService.build frames g)) {} policy args memory start_ out n k ∧
    f (out,n,k) = v

private structure Predictions (s : ViveProofs.Supplied.Snapshot) (name : String) (args : Actuals)
    (f : Dynamic.External.Output σ → α) (expected : List (List Bool × α)) : Prop where
  results : AllResults g start_ s name args f (expected.map Prod.snd)
  decisions : ∀ bs v, (bs,v) ∈ expected ↔
    ∃ out, Dynamic.External.Reported (ViveProofs.Expressions.Clients.compiled s) name (driver (WordService.build frames g)) {} policy args memory start_ bs out ∧ f out = v

private def explore {α : Type} [DecidableEq α] (c : Client s name name) (args : Actuals)
    (cover : WordService.covers frames c.graph) (sync : c.workers.Coherent args (WordService.build frames g))
    (f : Dynamic.External.Output σ → α) (expected : List (List Bool × α)) :
    Result {n // Predictions g start_ s name args f expected ∧ Dynamic.Deadline.Budget (SessionAt g start_ c args) n} := do
  match table : (probe g start_ s name args).collect 5 100 with
  | none => throw "incomplete lexical outcomes"
  | some rows =>
    if eq : rows.map (fun row => (row.1,f row.2)) = expected then
      have valid : c.workers.valid args := by intro h; cases h
      have service : Supplies c.graph c.workers.names (driver (WordService.build frames g)) (WordService.build frames g) := WordService.realizes cover g
      have works := c.workers.compatible sync
      have results : Predictions g start_ s name args f expected := by
        constructor
        · intro v
          rw [←eq,List.map_map]
          exact Translation.observed c valid works service table f
        · intro bs v
          rw [←eq]
          exact Translation.projection c valid works service table f
      match time : Dynamic.Deadline.measure (SessionAt g start_ c args) (rows.map Prod.fst) (List.range 300) with
      | some n => return ⟨n,results,((c.measure_iff valid works service table).mp time).1⟩
      | none => throw "the scheduler probe has not reached the deadline"
    throw "unexpected final values or memory"

private abbrev sleeper := WordService.build frames (WordService.parked Nat.succ)
private def Sleeping (s : ViveProofs.Supplied.Snapshot) :=
  Dynamic.External.Running (ViveProofs.Expressions.Clients.compiled s) "driven" (driver sleeper) {} policy [.word 0] memory 0

private theorem sleeps (c : Client s "driven" "driven") (cover : WordService.covers frames c.graph)
    (apart : c.workers.Separated [.word 0]) (ranges : Predictions sender 0 s "driven" [.word 0] finalPair replies) : Sleeping s := by
  have valid : c.workers.valid [.word 0] := by intro h; cases h
  have service : Supplies c.graph c.workers.names (driver supplier) supplier := WordService.realizes cover sender
  obtain ⟨v,n,k,seen,eq⟩ := (ranges.results (some [0,10],3)).mp List.mem_cons_self
  obtain ⟨b,r,fuel,tries,log,done⟩ := (c.results valid (c.workers.compatible (c.workers.outer apart)) service).mpr seen
  have host : k = 3 := (Prod.mk.inj eq).2
  exact Translation.parked (cfg := {}) (advance := Nat.succ) c valid apart cover done (by simp [host])

private def diagnostic := "task_probe timed out"

private def afterTwo : WordService.Fallible Nat := fun _ _ count =>
  if count < 2 then .ok (none,count+1) else .error diagnostic

private abbrev timeout := WordService.fallible frames afterTwo

private def TimedOut (s : ViveProofs.Supplied.Snapshot) :=
  Diagnostics (ViveProofs.Expressions.Clients.program s) "driven" timeout policy [.word 0] memory 0 diagnostic

private def confirmTimeout (c : Client s "driven" "driven") (cover : WordService.covers frames c.graph)
    (apart : c.workers.Separated [.word 0])
    (fit : Vive.Compiler.Correspondence.Lexical.Borrowed.aligned c.workers.proc [.word 0]) : Result (PLift (TimedOut s)) := do
  let session := c.workers.session (driver timeout) {} policy [.word 0] memory 0
  match seen : session.run (List.range 100) (fun _ _ => true) with
  | .error why =>
    if ok : why = diagnostic then
      have actual : Fails session diagnostic := ⟨_,_,ok ▸ seen⟩
      return ⟨by
        obtain ⟨b,hit⟩ := (c.workers.diagnostics (by intro h; cases h) (WordService.compliant cover afterTwo) (c.workers.outer apart) fit).mpr actual
        exact ⟨_,b,c.origin,hit⟩⟩
    throw why
  | .ok _ => throw "the failing poll did not reach the hosted caller"

run_cmd
  let s ← IO.ofExcept files
  let c ← IO.ofExcept (client s "driven")
  if ok : WordService.covers frames c.graph ∧ c.workers.unrestricted then
    let all ← IO.ofExcept (explore sender 0 c [.word 0] ok.1 (c.workers.outer (c.workers.any_input ok.2)) finalPair replies)
    have _ : Sleeping s := sleeps c ok.1 (c.workers.any_input ok.2) all.property.1
    Lean.logInfo m!"Two waits then a reply yield exactly 10 or 11 with supplier state 3. The sharp deadline is {all.val} turns."
    Lean.logInfo "An indefinitely waiting probe yields an infinite hosted execution of the same linked task caller."
    if fit : Vive.Compiler.Correspondence.Lexical.Borrowed.aligned c.workers.proc [.word 0] then
      let _ ← IO.ofExcept (confirmTimeout c ok.1 (c.workers.any_input ok.2) fit)
      Lean.logInfo "The hosted timeout after two waits matches a supplier diagnostic in the original source."
    else throwError "unexpected argument layout"
  else throwError "the provider signature differs from its staged implementation"

private def caller := "
report(n:Number)->Result[Number,Failure];
pub sample(edit data:Bytes,low:Number,high:Number)->Result[Number,Failure] !{spawn} {
  base := report(low)?;
  total := run(data,low,high)?;
  return Ok(base+total);
}
"

private def params : Actuals := [.view (.bytes ⟨0,0,5⟩),.word 2,.word 4]
private abbrev Sample := Option (List UInt64) × Array UInt8 × Nat

private def painted (out : Dynamic.External.Output Nat) : Sample :=
  (out.1,out.2.1.regions[0]!.data,out.2.2)

private def allEdits : List (List Bool × Sample) :=
  [([false],some [1,0],#[0,0,0,0,0],3),
   ([true,false],some [1,0],#[1,1,0,0,0],3),
   ([true,true,false],some [1,0],#[1,1,2,2,0],3),
   ([true,true,true],some [0,233],#[1,1,2,2,3],3)]

run_cmd
  let path := "../../surface/tests/concurrency/scopes/partition.vive"
  let txt := (← IO.FS.readFile path) ++ caller
  let source := Vive.Surface.ModuleGraph.single path txt (← IO.ofExcept (Vive.Surface.parseModule path txt))
  let s : ViveProofs.Supplied.Snapshot := .ofGraph {texts := [("library.vive",lib)]} source
  let c ← IO.ofExcept (client s "sample")
  if h : c.workers.unrestricted ∧ WordService.covers frames c.graph then
    let all ← IO.ofExcept (explore sender 0 c params h.2 (c.workers.outer (c.workers.any_input h.1)) painted allEdits)
    Lean.logInfo m!"Three editing workers and a delayed reply have exactly four outcomes and a sharp deadline of {all.val} turns."
  else throwError "incompatible worker or native declarations"

private def localPeer := "
private proc probe_peer in n:word out?:word ok n out err n out
  add out n 1
  return ok
end
"

private def branch (name left right input : String) := s!"
{name} in n:word out?:word ok n out err n out
  locals x:word a:word b:word
  {input}
  parallel {left} n a | {right} x b -> done done done done absent
done:
  add out a b
  return ok
absent:
  set out 0
  return err
end
"

private def activeLib (peer : String := localPeer) := serviceText "private proc probe_worker" ++ peer ++
  branch "proc report" "probe_worker" "probe_peer" "set x n"

private def nestedLib := localPeer ++ branch "private proc ask" "probe_peer" "probe_peer" "set x n" ++
  branch "proc report" "ask" "ask" "add x n 1"

private def fixedOffers := Dynamic.History.pack [false,true,false,true] Dynamic.History.marker

private def Payload (e : Dynamic.Session Nat) (n i : Nat) (v : UInt64) :=
  ∃ slots z, Finished e fixedOffers (List.replicate n i) (.returned true slots) z ∧ slots[2]? = some (some (.word v))

private def readPayload (e : Dynamic.Session Nat) (n i : Nat) : Result {v // Payload e n i v} :=
  match run : e.playback fixedOffers (List.replicate n i) with
  | .ok (.returned (.returned true slots) hs bs, (w,h), r) =>
    match word : (slots[(2 : Nat)]? : Option (Option Vive.Core.Reference.Value)) with
    | some (some (Vive.Core.Reference.Value.word v)) => .ok ⟨v,slots,(w.memory,r,h),⟨hs,bs,w,(e.played).mp run,rfl⟩,word⟩
    | _ => .error "missing observed word"
  | _ => .error "nested schedule failed to return"

private def nestedOutputs : List (Option (List UInt64)) :=
  [[1,0],[0,0],[0,4],[0,2],[0,6],[1,0],[0,0],[0,6],[0,4],[0,10]].map some

run_cmd
  let s ← IO.ofExcept (files nestedLib)
  let c ← IO.ofExcept (client s "driven")
  if ok : WordService.covers frames c.graph ∧ c.workers.allProtected ∧ outside c.graph ∧ !Dynamic.single c.graph then
    have valid : c.workers.valid [.word 0] := by intro h; cases h
    have free : c.workers.Permutable [.word 0] supplier := ⟨.inl ok.2.2.1,c.workers.protected_inputs ok.2.1⟩
    match table : (probe sender 0 s "driven" [.word 0]).collect 5 100 with
    | none => throwError "incomplete outcomes for two launching siblings"
    | some rows =>
      if eq : rows.map (Prod.fst ∘ Prod.snd) = nestedOutputs then
        have _ : AllResults sender 0 s "driven" [.word 0] Prod.fst nestedOutputs := by
          intro v
          rw [←eq]
          exact c.observe_all valid free (WordService.realizes ok.1 sender) table Prod.fst
        let e := SessionAt sender 0 c [.word 0]
        match time : Dynamic.Deadline.measure e (rows.map Prod.fst) (List.replicate 300 0) with
        | none => throwError "incomplete nested schedule"
        | some n =>
          have _ : Dynamic.Deadline.Budget e n :=
            ((c.measure_left_iff valid free (WordService.realizes ok.1 sender) table).mp time).1
          let l ← IO.ofExcept (readPayload e n 0)
          let r ← IO.ofExcept (readPayload e n 1)
          if l.val = r.val then throwError "expected competing grants"
          let goal : Option (List UInt64) := some [0,10]
          if late : goal ∉ (affordable e rows (n-1)).map Prod.fst then
            have _ : ∀ (ts : List Nat), ts.Nodup → ts.length = n-1 → ∀ vote m k,
                ¬c.workers.ResultAt (driver supplier) {} policy [.word 0] memory 0 goal m k ts vote := by
              intro ts fresh size vote m k got
              have mem := (c.within valid free (WordService.realizes ok.1 sender) table fresh).mpr ⟨vote,got⟩
              rw [size] at mem
              exact late (List.mem_map.mpr ⟨_,mem,rfl⟩)
            Lean.logInfo m!"The result 10 requires all {n} turns."
          else throwError "unexpected early result"
          Lean.logInfo m!"The same four proposals produce {l.val} with left priority and {r.val} with right priority."
          Lean.logInfo m!"Two siblings calling the same launch helper yield six distinct packets across ten lexical grant prefixes. All orders have a sharp deadline of {n} turns."
      else throwError "unexpected results with two launching siblings"
  else throwError "unexpected launch sites"

private def branchResults : List (List Bool × Option (List UInt64) × Nat) :=
  [([false,false],some [1,0],0),([false,true],some [0,11],3),
   ([true,false],some [1,0],0),([true,true],some [0,13],3)]

run_cmd
  let s ← IO.ofExcept (files activeLib)
  let c ← IO.ofExcept (client s "driven")
  if ok : WordService.covers frames c.graph ∧ c.workers.universal ∧ WordService.alone c.graph then
    have sync : c.workers.Coherent [.word 0] supplier :=
      c.workers.single_service (c.workers.inputs ok.2.1) ok.2.2 sender
    let all ← IO.ofExcept (explore sender 0 c [.word 0] ok.1 sync finalPair branchResults)
    Lean.logInfo m!"A lexical task scope followed by a framed fork with one polling worker yields four grant sequences and a sharp deadline of {all.val} turns."
  else throwError "unexpected concurrent provider profile"

private def counter : WordService.Generator Nat := fun name args count =>
  if name = "peer_probe" then
    if count < 4 then (none,count+1)
    else (some (true,fun _ => 20 + ((args[0]?).join.getD 0)),count+1)
  else sender name args count

private def counts (x : Dynamic.External.Output (WordService.Accounts Nat)) :=
  (x.1,x.2.2 "task_probe",x.2.2 "peer_probe")

private def peerResults : List (List Bool × Option (List UInt64) × Nat × Nat) :=
  [([false,false],some [1,0],0,0),([false,true],some [0,30],3,5),
   ([true,false],some [1,0],0,0),([true,true],some [0,32],3,5)]

run_cmd
  let peer := serviceText "private proc probe_peer" "raw_peer" "peer_probe"
  let s ← IO.ofExcept (files (activeLib peer))
  let c ← IO.ofExcept (client s "driven")
  if ok : WordService.covers frames c.graph ∧ c.workers.universal ∧ shared c.graph WordService.different then
    let g := WordService.keyed counter
    have sync : c.workers.Coherent [.word 0] (WordService.build frames g) :=
      c.workers.per_symbol (c.workers.inputs ok.2.1) ok.2.2 counter
    let all ← IO.ofExcept (explore g (fun _ => 0) c [.word 0] ok.1 sync counts peerResults)
    Lean.logInfo m!"Two simultaneous suppliers poll three and five times on every order that admits their fork. The sharp deadline is {all.val} turns."
  else throwError "unexpected shared supplier symbols"

private def firstIssue (e : Dynamic.Session Nat) (order n : Nat) :=
  ∃ t w, e.run (List.replicate n order) (fun _ _ => true) = .ok (t,w) ∧ e.step order w t (fun _ => true) = .error diagnostic

private def onset (e : Dynamic.Session Nat) (order : Nat) : Option {n // firstIssue e order n} :=
  (List.range 100).findSome? fun n =>
    match past : e.run (List.replicate n order) (fun _ _ => true) with
    | .ok (t,w) =>
      match next : e.step order w t (fun _ => true) with
      | .error msg => if h : msg = diagnostic then some ⟨n,t,w,past,h ▸ next⟩ else none
      | .ok _ => none
    | .error _ => none

private abbrev testProbe := WordService.recovery afterTwo sender

private def handles : List Bool × Dynamic.External.Output (WordService.Marked Nat) → Bool
  | ([_,false],v,_,k,msg) => v == some [1,0] && k == 0 && msg.isNone
  | ([_,true],_,_,_,msg) => msg == some diagnostic
  | _ => false

private def Cases (b : Dynamic.Bits) (out : Dynamic.External.Behavior Nat) :=
  if b 1 then out = .failed diagnostic else ∃ n, out = .returned (some [1,0]) (n,b.tail.tail,0)

private theorem agrees {v : Option (List UInt64)} (good : handles (pre,v,mem,k,msg)) (rest : Dynamic.Bits) :
    Cases (Dynamic.History.pack pre rest) (forecast Prod.fst Prod.snd v (mem,rest,k,msg)) := by
  rcases pre with _|⟨a,_|⟨b,_|⟨c,others⟩⟩⟩ <;> try contradiction
  cases b
  · simp only [handles,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at good
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := good
    exact ⟨mem,rfl⟩
  · have eq : msg = some diagnostic := beq_iff_eq.mp good
    rw [eq]
    rfl
  all_goals cases b <;> contradiction

private def Bounded (s : ViveProofs.Supplied.Snapshot) (limit : Nat) :=
  ∀ b, ∃ out, Cases b out ∧
    Meaning (ViveProofs.Expressions.Clients.program s) policy timeout "driven" [.word 0] (memory,b,0) out ∧
    Scheduled (ViveProofs.Expressions.Clients.compiled s) "driven" (driver timeout) {} policy [.word 0] (memory,b,0) limit out

private def maximum (c : Client s "driven" "driven") (cover : WordService.covers frames c.graph)
    (sync : c.workers.Coherent [.word 0] (WordService.build frames testProbe)) : Result {n // Bounded s n} := do
  match read : (probe testProbe (0,none) s "driven" [.word 0]).collect 3 100 with
  | none => throw "incomplete recovery probe"
  | some rows =>
    if ok : rows.all handles then
      have fit : c.workers.valid [.word 0] := by intro h; cases h
      have compatible := c.workers.compatible sync
      have model := WordService.comparison (names := c.workers.names) cover afterTwo sender
      match time : Dynamic.Deadline.measure (SessionAt testProbe (0,none) c [.word 0]) (rows.map Prod.fst) (List.range 100) with
      | none => throw "incomplete schedule of the recovery probe"
      | some n =>
        have cap := ((c.measure_iff fit compatible model.offered read).mp time).1
        return ⟨n,by
          intro bits
          obtain ⟨choices,r,v,m,⟨k,msg⟩,hit,rfl,source_,scheduled⟩ := c.forecast_all fit model compatible read cap rfl bits
          exact ⟨_,agrees (List.all_eq_true.mp ok _ hit) r,source_,scheduled⟩⟩
    throw "unexpected response while simulating a supplier timeout"

run_cmd
  let s ← IO.ofExcept (files activeLib)
  let c ← IO.ofExcept (client s "driven")
  let session := c.workers.session (driver timeout) {} policy [.word 0] memory 0
  let some l := onset session 0 | throwError "missing diagnostic from the left-priority worker"
  let some r := onset session 1 | throwError "missing diagnostic from the right-priority worker"
  if h : WordService.covers frames c.graph ∧ c.workers.universal ∧ WordService.alone c.graph ∧ l.val < r.val then
    let cap ← IO.ofExcept (maximum c h.1 (c.workers.single_service (c.workers.inputs h.2.1) h.2.2.1 testProbe))
    Lean.logInfo m!"The second grant determines timeout or refusal, within {cap.val} turns on every order."
    Lean.logInfo m!"The same supplier diagnostic follows {l.val} successful turns with left priority and {r.val} with right priority."
  else throwError "unexpected timing for a diagnostic while a sibling runs"

private def fragile := localPeer ++ serviceText "private proc probe_worker" ++
  branch "private proc ask_left" "probe_worker" "probe_peer" "set x n" ++
  branch "private proc ask_right" "probe_peer" "probe_peer" "set x n" ++
  branch "proc report" "ask_left" "ask_right" "add x n 1"

private def observed_ : Result (Dynamic.External.Output Nat) → Sum String (Option (List UInt64))
  | .error msg => .inl msg
  | .ok out => .inr out.1

private def fragileValues : List (Sum String (Option (List UInt64))) :=
  [4,6].flatMap fun v => [.inr (some [1,0]),.inr (some [0,0]),.inr (some [0,v]),.inl diagnostic,.inl diagnostic]

run_cmd
  let s ← IO.ofExcept (files fragile)
  let c ← IO.ofExcept (client s "driven")
  if ready : WordService.covers frames c.graph ∧ c.workers.allProtected ∧ WordService.alone c.graph then
    let r := SessionAt testProbe (0,none) c [.word 0]
    have valid : c.workers.valid [.word 0] := by intro h; cases h
    have law := WordService.comparison (names := c.workers.names) ready.1 afterTwo sender
    have sync : c.workers.Permutable [.word 0] (WordService.build frames testProbe) := by
      refine ⟨?_,c.workers.protected_inputs ready.2.1⟩
      have no : NoErrors (WordService.build frames testProbe) := fun _ _ _ _ => WordService.ok ..
      rw [retained no]
      exact WordService.lone ready.2.2 testProbe
    match table : (probe testProbe (0,none) s "driven" [.word 0]).collect 5 150 with
    | none => throwError "incomplete nested timeout probe"
    | some rows =>
      match time : Dynamic.Deadline.measure r (rows.map Prod.fst) (List.replicate 150 0) with
      | none => throwError "missing duration for the trial provider"
      | some n =>
        have cap := ((c.measure_left_iff valid sync law.offered table).mp time).1
        if eq : (possibilities rows Prod.fst Prod.snd).map observed_ = fragileValues then
          have _ : ∀ ts : List Nat, ts.Nodup → n ≤ ts.length → ∀ v, v ∈ fragileValues ↔
              ∃ out, (∃ vote, Received c.graph c.workers.proc (driver timeout) {} policy [.word 0] memory 0 ts vote out) ∧ observed_ out = v := by
            intro ts fresh le v
            rw [←eq,List.mem_map]
            exact exists_congr fun out => and_congr_left fun _ => c.forecast_order valid law sync table rfl cap le fresh
          Lean.logInfo m!"With competing launches and a fallible supplier, every order with {n} fresh timestamps admits exactly four return packets and the timeout diagnostic."
        else throwError "unexpected responses from the nested timeout"
  else throwError "unsupported trial layout"

private def sharedLibrary := serviceText "private proc probe_worker" ++
  branch "proc report" "probe_worker" "probe_worker" "add x n 1"

private def rate (double : Bool) : Alternatives.Template := fun _ args =>
  some (true,fun _ => ((args[0]?).join.getD 0) * (if double then 2 else 1))

private def pricePackets : List (Option (List UInt64)) :=
  [(1,3),(2,5),(1,4),(2,6)].flatMap fun (a,b) => [some [1,0],some [0,a],some [1,0],some [0,b]]

private def varying : WordService.Generator Nat := fun key args state => (rate (state != 0) key args,state+1)
private theorem priced : Alternatives.Admits rate varying := fun _ _ h => ⟨h != 0,rfl⟩

run_cmd
  let s ← IO.ofExcept (files sharedLibrary)
  let c ← IO.ofExcept (client s "driven")
  if ready : WordService.covers frames c.graph ∧ c.workers.allProtected then
    let e := SessionAt varying 0 c [.word 0]
    let l ← IO.ofExcept (readPayload e 100 0)
    let r ← IO.ofExcept (readPayload e 100 1)
    if l.val = r.val then throwError "expected two different orders of the shared supplier"
    have valid : c.workers.valid [.word 0] := by intro h; cases h
    have _ : ∀ v mem k,
        Occurs (ViveProofs.Expressions.Clients.compiled s) "driven" (driver (WordService.build frames varying)) {} policy [.word 0] memory 0 v mem k →
          Alternatives.YieldsWith (Alternatives.words frames rate) (ViveProofs.Expressions.Clients.program s) "driven" policy [.word 0] memory v mem :=
      fun _ _ _ hit => Alternatives.contained (g := WordService.build frames varying) c valid
        (Alternatives.valid ready.1 rate) (c.workers.protected_inputs ready.2) (Alternatives.admitted priced) hit
    let rules := Alternatives.words frames rate
    match batch_ : Alternatives.explore rules (ViveProofs.Expressions.Clients.program s) "driven" policy [.word 0] memory [false,true] 2 3 100 with
    | none => throwError "incomplete two-rate contract exploration"
    | some batch =>
      have letter : ∀ x : Bool, x ∈ [false,true] := by intro x; cases x <;> simp
      have _ : ∀ v m, (v,m) ∈ Alternatives.results batch ↔
        Alternatives.Observable rules (ViveProofs.Expressions.Clients.compiled s) "driven" {} policy [.word 0] memory v m :=
        fun _ _ => Alternatives.exhaustive c valid (Alternatives.valid ready.1 rate) (c.workers.protected_inputs ready.2) letter batch_
      if eq : (Alternatives.results batch).map Prod.fst = pricePackets then
        Lean.logInfo m!"The shared supplier contract yields exactly refusal and the integers from 1 to 6."
      else throwError "unexpected contract results {repr ((Alternatives.results batch).map Prod.fst)}"
      let root := Alternatives.origin c.workers {} policy [.word 0] memory
      match time : Alternatives.measure root rules batch 100 with
      | none => throwError "missing elapsed time for provider choices"
      | some n =>
        have _ : Alternatives.Budget root rules n :=
          ((Alternatives.measure_iff c valid (Alternatives.valid ready.1 rate) (c.workers.protected_inputs ready.2) letter batch_).mp time).1
        Lean.logInfo m!"All providers that choose either rate at each call have a sharp deadline of {n} turns."
    Lean.logInfo m!"A shared supplier charges the second worker twice its argument. Reversing the order changes {l.val} to {r.val}. Every result meets the lexical per-call contract."
  else throwError "unavailable shared supplier"

end Delayed
