-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Counting
import Vive.Compiler.Correspondence.Lexical.Labels

/-! Check the positions suggested by the compiler for a lexical block.
    Each segment establishes the precondition of the next statement.
    A backedge establishes the same entry condition as the first visit. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.IR

structure Hints where
  pc : Surface.Site → Result Nat
  home : Surface.Token → Result (List Arg)
  parameter : String → Result (List Arg)
  count : Surface.Token → Result Count.Places := fun _ => .error "missing range"
  label : Nat → Result Position := fun _ => .error "missing provider label"
  impossible : Labels.CheckFault := fun _ _ => none

def Hints.position (h : Hints) (s : Surface.Site) (layout : Layout) : Result Position := do
  return ⟨← h.pc s,layout⟩

private def Hints.caseLayout (h : Hints) (arm : Arm) (outer : Layout) : Result Layout := do
  let names ← arm.names.mapM fun (n,p) => do
    return (Binding.named n.text,Home.mk (← h.home n) p.shape)
  return names ++ outer

structure Derivation (w : Worker) (block : Block) (edges : Edges) where
  start : Destination
  sound : Implements w start.accept (syntaxPlan.block block) edges.resolve

private def atSite (s : Surface.Site) (r : Result α) :=
  r.mapError (fun why => s!"{s.line}:{s.column}: {why}")

def derive (w : Worker) (knowledge : Knowledge w.proc) (hints : Hints) (layout : Layout) (edges : Edges) :
    (block : Block) → Result (Derivation w block edges)
  | .labels first steps => do
    let pos := Position.mk 0 layout
    let sites ← tabulate (n := steps.size) fun i => hints.label i.val
    let proof ← Labels.validate hints.impossible w knowledge pos first steps sites edges
    return ⟨.of pos,proof.down⟩
  | .done => .ok ⟨edges.next, Implements.pure (fun _ => rfl)⟩
  | .ret site e => do
    let pos ← hints.position site layout
    let r ← atSite site (check w knowledge pos [] _ edges.resolve (returned e edges))
    return ⟨.of pos,r.down⟩
  | .transfer site again => do
    let pos ← hints.position site layout
    let r ← atSite site (checkPure w knowledge pos [edges.again,edges.leave] _ edges.resolve (transfer again edges))
    return ⟨.of pos,r.down⟩
  | .declare n d e body => do
    let home : Home := ⟨← hints.home n, d⟩
    let nested ← derive w knowledge hints ((.named n.text,home) :: layout) edges.nested body
    let pos ← hints.position n.toSite layout
    let out := {edges with next := nested.start}
    let r ← atSite n.toSite (check w knowledge pos [out.next] (enter true n.text d e) out.resolve (assign true n.text d e out))
    return ⟨.of pos, r.down.after (nested.sound.seq (Implements.pure (edges.pop ·)))⟩
  | .assign n d e rest => do
    let tail ← derive w knowledge hints layout edges rest
    let pos ← hints.position n.toSite layout
    let out := {edges with next := tail.start}
    let r ← atSite n.toSite (check w knowledge pos [out.next] (enter false n.text d e) out.resolve (assign false n.text d e out))
    return ⟨.of pos, r.down.after tail.sound⟩
  | .effect s e rest => do
    let tail ← derive w knowledge hints layout edges rest
    let pos ← hints.position s layout
    let out := {edges with next := tail.start}
    let first ← atSite s (check w knowledge pos [out.next] (executeEffect e) out.resolve (discard e out))
    return ⟨.of pos,first.down.after tail.sound⟩
  | .inspect s e arms bodies rest => do
    let tail ← derive w knowledge hints layout edges rest
    let out := {edges with next := tail.start}
    let handlers ← tabulate (α := fun i => Derivation w (bodies i) (out.under arms[i].names.length)) fun (i : Fin arms.size) => do
      let inner ← hints.caseLayout arms[i] layout
      derive w knowledge hints inner (out.under arms[i].names.length) (bodies i)
    let pos ← hints.position s layout
    let dest := fun i => (handlers i).start
    let r ← atSite s (check w knowledge pos (List.ofFn dest) (arms.subject e) (arms.enter dest out) (arms.branch e out dest))
    return ⟨.of pos, (r.down.inspect (fun i => (handlers i).sound)).after (d := edges) tail.sound⟩
  | .branch s cond yes no rest => do
    let tail ← derive w knowledge hints layout edges rest
    let out := {edges with next := tail.start}
    let y ← derive w knowledge hints layout out yes
    let n ← derive w knowledge hints layout out no
    let pos ← hints.position s layout
    let c ← atSite s (check w knowledge pos [y.start,n.start] (choice cond) (out.choose y.start n.start) (branching cond out y.start n.start))
    return ⟨.of pos, (c.down.select y.sound n.sound).after (d := edges) tail.sound⟩
  | .loop s cond body rest => do
    let tail ← derive w knowledge hints layout edges rest
    let pos ← hints.position s layout
    let out := Edges.mk (.of pos) tail.start (.of pos)
    let b ← derive w knowledge hints layout out body
    let c ← atSite s (check w knowledge pos [b.start,tail.start] (choice cond) (out.choose b.start tail.start) (branching cond out b.start tail.start) 1)
    return ⟨.of pos, c.down.iterate b.sound tail.sound⟩
  | .count binder d bound body rest => do
    let n := binder.text
    let loc := binder.toSite
    let tail ← derive w knowledge hints layout edges rest
    let places ← hints.count binder
    let pos ← hints.position loc layout
    let test := Position.mk places.test (places.layout n d false layout)
    let inner := places.layout n d true layout
    let head := Destination.of test
    let stop := Count.stop tail.start
    let route := Edges.mk head stop head
    let ⟨step,next⟩ ← atSite loc (Count.latch w knowledge n inner route places.advance)
    let work ← derive w knowledge hints inner (Edges.mk step stop step) body
    let out := {edges with next := head}
    let init ← atSite loc (check w knowledge pos [head] (Count.setup n bound) out.resolve (Count.entered n bound out))
    let cond ← atSite loc (check w knowledge test [work.start,stop] (choice Count.condition)
      (route.choose work.start stop) (branching Count.condition route work.start stop) 1)
    return ⟨.of pos, init.down.count cond.down work.sound next tail.sound⟩

def rawAt (slots : List Nat) : Layout :=
  [(.named "", ⟨slots.map Arg.reg,.row (List.replicate slots.length .word)⟩)]

def rawLayout (params : Nat) : Layout := rawAt (List.range params)

def origin (params : Nat) : Position := ⟨0,rawLayout params⟩

def invocation (p : Procedure) : Action :=
  after (.pure (fun vars => arguments p (vars.flatMap Prod.snd))) p.body.run

def entryPlan (p : Procedure) : Script (invocation p) :=
  syntaxPlan.after (.pure (fun (vars : Scope) => arguments p (vars.flatMap Prod.snd))) (syntaxPlan.block p.body)

def resultWidth (q : CheckedProc) := (q.decl.args.filter (!·.live)).length

def ABI (q : CheckedProc) (ins outs : Nat) :=
  q.decl.args.map (·.live) = List.replicate ins true ++ List.replicate outs false

instance : Decidable (ABI q i k) := by unfold ABI; infer_instance

theorem ABI.arity (h : ABI q ins outs) : q.decl.args.length = ins+outs := by
  simpa using congrArg List.length h

theorem ABI.width (h : ABI q ins outs) : resultWidth q = outs := by
  have eq := congrArg (fun bs => (bs.filter (!·)).length) h
  simpa [resultWidth,List.filter_map,Function.comp_def] using eq

structure Valid (p : Procedure) (w : Worker) : Prop where
  plain : w.ports = []
  vector : w.encoding = .packet
  output : w.output = p.arity
  abi : ABI w.proc w.output w.result.width
  sound : Implements w (Destination.of (origin w.output)).accept (entryPlan p) ({} : Edges).resolve

theorem Valid.arity (h : Valid p w) : w.proc.decl.args.length = w.output+w.result.width := h.abi.arity

def Procedure.worker (p : Procedure) (q : CheckedProc) (imports : Imports := isolated) : Worker :=
  ⟨q,p.arity,p.result,imports,[],.packet⟩

def deriveProcedure (hints : Hints) (w : Worker) (p : Procedure) (pos : Position) :
    Result (PLift (Implements w (Destination.of pos).accept (entryPlan p) ({} : Edges).resolve)) := do
  let layout ← p.params.mapM fun (n,d) => do return (Binding.named n,Home.mk (← hints.parameter n) d)
  let knowledge := Knowledge.infer w.proc
  let b ← derive w knowledge hints layout {} p.body
  let r ← checkPure w knowledge pos [b.start] (fun vars => arguments p (vars.flatMap Prod.snd))
    (Edges.resolve {next := b.start}) (entry p b.start)
  return ⟨r.down.after b.sound⟩

def validate (hints : Hints) (p : Procedure) (q : CheckedProc) (imports : Imports := isolated) :
    Result (PLift (Valid p (p.worker q imports))) := do
  if arity : ABI q p.arity p.result.width then
    let w := p.worker q imports
    let r ← deriveProcedure hints w p (origin w.output)
    return ⟨⟨rfl,rfl,rfl,arity,r.down⟩⟩
  throw "argument places differ from the declared input and result widths"

end Vive.Compiler.Correspondence.Lexical
