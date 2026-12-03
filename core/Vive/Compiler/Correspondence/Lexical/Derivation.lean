-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Transitions
import Vive.Compiler.Correspondence.Lexical.Implements

/-! Check the positions suggested by the compiler for a lexical block.
    Each segment establishes the precondition of the next statement.
    A backedge establishes the same entry condition as the first visit. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.IR

structure Hints where
  pc : Surface.Site → Result Nat
  home : Surface.Token → Result Arg
  parameter : String → Result Arg

def Hints.position (h : Hints) (s : Surface.Site) (layout : Layout) : Result Position := do
  return ⟨← h.pc s,layout⟩

structure Derivation (w : Worker) (block : Block) (edges : Edges) where
  start : Destination
  sound : Implements w start.accept block.run edges.resolve

private def atSite (s : Surface.Site) (r : Result α) :=
  r.mapError (fun why => s!"{s.line}:{s.column}: {why}")

def derive (w : Worker) (knowledge : Knowledge w.proc) (hints : Hints) (layout : Layout) (edges : Edges) :
    (block : Block) → Result (Derivation w block edges)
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
    let nested ← derive w knowledge hints ((n.text,home) :: layout) edges.nested body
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

def rawLayout (params : Nat) : Layout :=
  (List.range params).map fun i => ("",Home.mk (.reg i) .word)

def origin (params : Nat) : Position := ⟨0,rawLayout params⟩

def invocation (p : Procedure) : Action :=
  after (.pure (fun vars => arguments p (vars.map Prod.snd))) p.body.run

structure Valid (p : Procedure) (w : Worker) : Prop where
  output : w.output = p.params.length
  arity : w.proc.decl.args.length = w.output+1
  sound : Implements w (Destination.of (origin w.output)).accept (invocation p) ({} : Edges).resolve

def Procedure.worker (p : Procedure) (q : CheckedProc) (imports : Imports := isolated) : Worker :=
  ⟨q,p.params.length,p.result,imports⟩

def validate (hints : Hints) (p : Procedure) (q : CheckedProc) (imports : Imports := isolated) :
    Result (PLift (Valid p (p.worker q imports))) := do
  if arity : q.decl.args.length = p.params.length+1 then
    let w := p.worker q imports
    let layout ← p.params.mapM fun (n,d) => do return (n,Home.mk (← hints.parameter n) d)
    let knowledge := Knowledge.infer q
    let b ← derive w knowledge hints layout {} p.body
    let r ← checkPure w knowledge (origin w.output) [b.start] (fun vars => arguments p (vars.map Prod.snd))
      (Edges.resolve {next := b.start}) (entry p b.start)
    return ⟨⟨rfl,arity,r.down.after b.sound⟩⟩
  throw "requires scalar parameters and one result"

end Vive.Compiler.Correspondence.Lexical
