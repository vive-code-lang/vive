-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Dispatch
import Vive.C.Views.Seeking.Path
import Vive.C.Views.SpanCopy.Program
import Vive.C.Views.Lanes.Path
import Vive.C.Views.Prefix.Run
import Vive.C.Views.Tiling.Run
import Vive.C.Views.Relocate.WholeMove
import Vive.C.Views.Mapping.Result
import Vive.C.Views.Affine.Model
import Vive.C.Views.Rectangle.Model
import Vive.C.Views.Paint.Cursor

/-! Interpret calls in a supplied unit. Each activation owns its
    local words and descriptors. The heap is shared across the
    stack. A return restores the addressed caller objects before
    taking the status-dependent continuation. -/
namespace Vive.C.Views.Program

structure Saved where
  worker : Worker
  slots : Slots
  routes : List Call.Route
  site : Call.Site

inductive Next where
  | go (worker : Worker) (f : Frame) (stack : List Saved)
  | inside (worker : Worker) (f : Frame) (c : Counted.Cursor) (stack : List Saved)
  | comparing (worker : Worker) (f : Frame) (scan : Option Scan.Cursor) (stack : List Saved)
  | delayed (f : Frame) (resume : Next) (tail : Nat)
  | painting (worker : Worker) (f : Frame) (c : Paint.Cursor) (stack : List Saved)
  | writing (worker : Worker) (f : Frame) (place : Scalar.Place) (lo : UInt64) (finish : String) (stack : List Saved)
  | stop (ok : Bool) (slots : Slots) (heap : Heap)
  | undefined

def leave (ok : Bool) (slots : Slots) (heap : Heap) : List Saved → Next
  | [] => .stop ok slots heap
  | k::stack =>
    let caller := Call.restore k.slots slots k.routes
    .go k.worker ⟨k.site.toInvocation.exit ok,caller,heap⟩ stack

def enter (find : Resolver) (site : Call.Site) (caller : Worker) (s : Slots) (m : Heap) (stack : List Saved) : Option Next := do
  if ← site.rejected (lookup caller.vars s) then return .go caller ⟨site.refusal,s,m⟩ stack
  let target ← find site.symbol
  let routes ← site.routes caller.vars target.worker.params
  let args ← Call.gather caller.vars s m routes
  let w ← select find target args
  return .go w (initial w args m) (⟨caller,s,routes,site⟩::stack)

def first (p : Product) (w : Worker) (f : Frame) (stack : List Saved) : Next :=
  match p.prepare w.vars f.slots with
  | none => .undefined
  | some (updated,lo) => .writing w {f with slots := updated} p.low lo p.finish stack

def last (w : Worker) (f : Frame) (place : Scalar.Place) (lo : UInt64) (finish : String) (stack : List Saved) : Next :=
  match putWord w.vars f.slots place lo with
  | none => .undefined
  | some output => .go w ⟨finish,output,f.heap⟩ stack

def calculate (p : Calculation) (w : Worker) (f : Frame) (stack : List Saved) : Next :=
  match p.step w.vars f.slots with
  | none => .undefined
  | some (label,slots) => .go w ⟨label,slots,f.heap⟩ stack

def increment (w : Worker) (f : Frame) (stack : List Saved) (i : Iteration.Increment) : Next :=
  match i.run w.vars f.slots with
  | some (l,s) => .go w ⟨l,s,f.heap⟩ stack
  | none => .undefined

def ordinary (find : Resolver) (w : Worker) (f : Frame) (stack : List Saved) (host : ByteIO.Host := Packed.portable) : Next :=
  match w.fetch f.label with
  | some (.increment i) => increment w f stack i
  | some (.calculation d) => calculate d w f stack
  | some (.product p) => first p w f stack
  | some (.call site) => (enter find site w f.slots f.heap stack).getD .undefined
  | _ => match step w f host with
    | .running f => .go w f stack
    | .returned ok s m => leave ok s m stack
    | .undefined => .undefined

def inside (w : Worker) (f : Frame) (c : Counted.Cursor) (stack : List Saved) (host : ByteIO.Host := Packed.portable) : Next :=
  match c.step w.vars f host with
  | some (next,some cursor) => .inside w next cursor stack
  | some (next,none) => .go w next stack
  | none => .undefined

def startLoop (find : Resolver) (w : Worker) (f : Frame) (stack : List Saved) (host : ByteIO.Host)
    (loop : Counted.Loop) (opened : Option (Option Counted.Cursor)) : Next :=
  match opened with
  | none => .undefined
  | some none => ordinary find w {f with label := loop.gate.no} stack host
  | some (some c) => inside w {f with label := loop.head} c stack host

def paint (w : Worker) (f : Frame) (c : Paint.Cursor) (ks : List Saved) : Next :=
  match c.next w.vars f.slots f.heap with
  | none => .undefined
  | some (.more next heap) => .painting w {f with heap} next ks
  | some (.done dst slots heap) => .go w ⟨dst,slots,heap⟩ ks

/-- Charge a fused branch the cost of its corresponding labeled
    instructions. The result is resumed when the budget covers them. -/
def pause (f : Frame) (resume : Next) : Nat → Next
  | 0 => resume
  | n+1 => .delayed f resume n

def delay (w : Worker) (f : Frame) (ks : List Saved) := pause f (.go w f ks)

def openMap (find : Resolver) (w : Worker) (f : Frame) (stack : List Saved) (host : ByteIO.Host) (p : Mapping.Plan) : Next :=
  match p.open? w.vars f.slots with
  | none => .undefined
  | some none => ordinary find w {f with label := p.fallback} stack host
  | some (some job) =>
    let ended := p.finish find host job w f
    match ended.result with
    | none => pause f .undefined (ended.steps-1)
    | some (ok,target) => pause target (leave ok target.slots target.heap stack) (ended.steps-1)

def openRectangle (find : Resolver) (w : Worker) (f : Frame) (stack : List Saved) (host : ByteIO.Host) (p : Rectangle.Plan) : Next :=
  match p.open? w.vars f.slots with
  | none => .undefined
  | some none => ordinary find w {f with label := p.fallback} stack host
  | some (some j) =>
    let run := p.run find w f j
    pause f (run.result.elim .undefined fun end_ => .go w end_ stack) (run.steps-1)

def openAffine (find : Resolver) (w : Worker) (f : Frame) (stack : List Saved) (host : ByteIO.Host) (p : Affine.Loop) : Next :=
  match p.toGuard.open? w.vars f.slots with
  | none => .undefined
  | some none => ordinary find w {f with label := p.fallback} stack host
  | some (some n) =>
    let run := p.run find w host f n
    pause f (run.result.elim .undefined fun end_ => .go w end_ stack) (run.steps-1)

def openMove (find : Resolver) (w : Worker) (f : Frame) (stack : List Saved) (host : ByteIO.Host) (p : Relocate.Whole) : Next :=
  match test (lookup w.vars f.slots) p.guard_ with
  | none => .undefined
  | some false => ordinary find w {f with label := p.direct} stack host
  | some true =>
    match p.project.capture w.vars f.slots with
    | none => .undefined
    | some j =>
      match p.finish j w f.slots f.heap with
      | none => .undefined
      | some target => delay w target stack (7*j.laps.toNat)

def openRelocation (find : Resolver) (w : Worker) (f : Frame) (stack : List Saved) (host : ByteIO.Host) (p : Relocate.Plan) : Next :=
  match p.capture w.vars f.slots with
  | none => .undefined
  | some j =>
    if j.test p.minimum then
      match p.finish j w f.slots f.heap with
      | none => .undefined
      | some target => delay w target stack (p.cost j)
    else ordinary find w {f with label := p.fallback} stack host

def openPaint (find : Resolver) (w : Worker) (f : Frame) (stack : List Saved) (host : ByteIO.Host) (p : Paint.Plan) : Next :=
  match p.open? w.vars f.slots with
  | none => .undefined
  | some none => ordinary find w {f with label := p.fallback} stack host
  | some (some j) => paint w f j.begin stack

def scan (w : Worker) (f : Frame) (cursor : Option Scan.Cursor) (stack : List Saved) (host : ByteIO.Host := Packed.portable) : Next :=
  match cursor with
  | some c =>
    match c.next f.heap with
    | none => .undefined
    | some (.more next) => .comparing w f (some next) stack
    | some (.done sign) => .comparing w {f with label := c.job.plan.edges.choose sign} none stack
  | none =>
    match step w f host with
    | .running next => .comparing w next none stack
    | .returned ok s m => leave ok s m stack
    | .undefined => .undefined

def openScan (find : Resolver) (w : Worker) (f : Frame) (stack : List Saved) (host : ByteIO.Host) (p : Scan.Plan) : Next :=
  match p.open? w.vars f.slots with
  | none => .undefined
  | some none => ordinary find w {f with label := p.direct} stack host
  | some (some j) => scan w f (some j.begin) stack host

def decideBranch (find : Resolver) (w : Worker) (f : Frame) (stack : List Saved) (host : ByteIO.Host)
    (chosen : Option String) : Next :=
  match chosen with
  | none => .undefined
  | some label => ordinary find w {f with label} stack host

/-- Charge the internal scalar path for each skipped byte before
    resuming with the physical post-search slots. -/
def charge (frame : Frame) (result : Next) (cost : Nat) : Nat → Next
  | 0 => result
  | n+1 => pause frame (charge frame result cost n) cost

/-- The repeat helper takes its mismatch edge after the matching prefix.
    On exhaustion the physical worker resumes its ordinary bounds test. -/
def finishSeeking (find : Resolver) (w : Worker) (f : Frame) (ks : List Saved) (host : ByteIO.Host) (p : Seeking.Plan) : Next :=
  match p.query.exit? with
  | none => ordinary find w f ks host
  | some miss =>
    let s := f.slots
    let read := lookup w.vars s
    match getView w.vars s p.view, value read (Lanes.word p.cursor), value read p.limit.expr with
    | some d, some i, some bound =>
      if i < bound ∧ i < d.len then
        match (d.load? f.heap i).bind (fun x => putWord w.vars s p.last x.toUInt64) with
        | some t => delay w {f with label := miss,slots := t} ks (Seeking.finalCost w p miss - 1)
        | none => .undefined
      else ordinary find w f ks host
    | _,_,_ => .undefined

def openSeeking (find : Resolver) (w : Worker) (f : Frame) (ks : List Saved) (host : ByteIO.Host) (p : Seeking.Plan) :=
  match p.capture w.vars f.slots f.heap with
  | none => Next.undefined
  | some (n,s) =>
    let final := {f with label := p.direct,slots := s}
    charge final (finishSeeking find w final ks host p) (Seeking.cost w p) n

def openSpanCopy (find : Resolver) (w : Worker) (f : Frame) (ks : List Saved) (host : ByteIO.Host) (p : SpanCopy.Plan) :=
  match p.capture w.vars f.slots with
  | none => Next.undefined
  | some j =>
    if j.test p then
      match p.resume j w f.slots f.heap with
      | none => Next.undefined
      | some after_ => delay w after_ ks (j.count.toNat*SpanCopy.cost w p-1)
    else ordinary find w {f with label := p.fallback} ks host

def openLanes (find : Resolver) (w : Worker) (f : Frame) (ks : List Saved) (host : ByteIO.Host) (p : Lanes.Plan) :=
  match p.run w.vars f.slots f.heap with
  | none => Next.undefined
  | some (0,_) => ordinary find w {f with label := p.fallback} ks host
  | some (n+1,out) => delay w ⟨p.fallback,out,f.heap⟩ ks ((n+1)*Lanes.cost w p-1)

def openPrefix (find : Resolver) (w : Worker) (f : Frame) (ks : List Saved)
    (host : ByteIO.Host) (p : Prefix.Plan) (enabled := true) :=
  match p.run w f enabled with
  | none => Next.undefined
  | some none => ordinary find w {f with label := p.fallback} ks host
  | some (some (n,r)) =>
    let next := match r with
      | .undefined => Next.undefined
      | .running out => .go w out ks
      | .returned ok slots heap => leave ok slots heap ks
    pause f next (n-1)

def openBatch (find : Resolver) (w : Worker) (f : Frame) (stack : List Saved) (host : ByteIO.Host) (b : Motion.Batch) :=
  match b.run w.vars f.slots with
  | some out => ordinary find w ⟨b.target,out,f.heap⟩ stack host
  | none => Next.undefined

/-- One instruction includes any dispatch at its entry. The
    selected physical label executes with the same frame and heap. -/
def mark (find : Resolver) (w : Worker) (f : Frame) (stack : List Saved) (host : ByteIO.Host) (p : Hoisted.Set) : Next :=
  match p.run w.vars f.slots with
  | some s => ordinary find w ⟨p.target,s,f.heap⟩ stack host
  | none => .undefined

def opening (find : Resolver) (w : Worker) (f : Frame) (stack : List Saved) (host : ByteIO.Host) (o : Iteration.Opening) : Next :=
  match o.pick w.vars f.slots with
  | some (l,s) => ordinary find w ⟨l,s,f.heap⟩ stack host
  | none => .undefined

def advance (find : Resolver) (w : Worker) (f : Frame) (stack : List Saved) (host : ByteIO.Host := Packed.portable) : Next :=
  match w.fetch f.label with
  | some (.calculation (.batch p)) => openBatch find w f stack host p
  | some (.seeking p) => openSeeking find w f stack host p
  | some (.spanCopy p) => openSpanCopy find w f stack host p
  | some (.prefixScan p) => openPrefix find w f stack host p
  | some (.lanes p) => openLanes find w f stack host p
  | some (.scan p) => openScan find w f stack host p
  | some (.mapping p) => openMap find w f stack host p
  | some (.affine p) => openAffine find w f stack host p
  | some (.rectangle p) => openRectangle find w f stack host p
  | some (.fill p) => openPaint find w f stack host p
  | some (.tiled s) => startLoop find w f stack host s.loop (s.open? (lookup w.vars f.slots))
  | some (.counted t) => startLoop find w f stack host t (t.open? (lookup w.vars f.slots))
  | some (.gate t) => decideBranch find w f stack host (t.choose (lookup w.vars f.slots))
  | some (.memmove r) => openMove find w f stack host r
  | some (.relocate r) => openRelocation find w f stack host r
  | some (.mark p) => mark find w f stack host p
  | some (.opening o) => opening find w f stack host o
  | some (.preheader g) => decideBranch find w f stack host (g.choose (lookup w.vars f.slots))
  | some (.capacity c) => decideBranch find w f stack host (c.choose (lookup w.vars f.slots))
  | some (.bounded b) => decideBranch find w f stack host (b.choose (lookup w.vars f.slots))
  | _ => ordinary find w f stack host

def runFrom (find : Resolver) (host : ByteIO.Host) (fuel : Nat) (current : Next) : Status :=
  match fuel,current with
  | _,.stop ok s m => .returned ok s m
  | _,.undefined => .undefined
  | 0,.go _ f _ | 0,.inside _ f .. | 0,.comparing _ f .. | 0,.delayed f .. | 0,.painting _ f .. | 0,.writing _ f .. => .running f
  | n+1,.go w f stack => runFrom find host n (advance find w f stack host)
  | n+1,.inside w f c stack => runFrom find host n (inside w f c stack host)
  | n+1,.comparing w f c stack => runFrom find host n (scan w f c stack host)
  | n+1,.delayed f next k => runFrom find host n (pause f next k)
  | n+1,.painting w f c stack => runFrom find host n (paint w f c stack)
  | n+1,.writing w f place lo finish stack => runFrom find host n (last w f place lo finish stack)

def execute (find : Resolver) (fuel : Nat) (w : Worker) (f : Frame) (stack : List Saved)
    (host : ByteIO.Host := Packed.portable) : Status :=
  runFrom find host fuel (.go w f stack)

def launch (find : Resolver) (target : Option Callable) (fuel : Nat) (args : Slots) (heap : Heap)
    (host : ByteIO.Host := Packed.portable) : Status :=
  match target.bind (select find · args) with
  | some w => execute find fuel w (initial w args heap) [] host
  | none => .undefined

def invoke (texts : List String) (symbol : String) (fuel : Nat) (args : Slots) (heap : Heap)
    (host : ByteIO.Host := Packed.portable) : Status :=
  let idx := index texts
  let find := idx.get Callable.name
  launch find (find symbol) fuel args heap host

end Vive.C.Views.Program
