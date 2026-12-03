-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Waiting.Network.Control

/-! Each move explores the control branch of one real instruction.
    Register-dependent tests may follow either edge. Calls transfer
    the publication grant, and joins restore the grant the children
    actually return. -/
namespace Vive.Core.Reference.Interleaving.Waiting.Network

def enter (p : Checked) (q : CheckedProc) (pc : Nat) (name : String) (reader : Reader) (ks : Stack)
    (yes no : Nat) : Option Cursor := do
  let child ← p.findProc? name
  let cut := (Capabilities.callCut q pc child.decl).2.1
  let (passed,kept) ← pub.split cut reader
  return .run child.decl.name 0 passed (⟨q.decl.name,yes,no,cut,kept⟩ :: ks)

def launch (p : Checked) (q : CheckedProc) (pc : Nat) (reader : Reader) (ks : Stack) : Option Cursor := do
  let site ← (Parallel.site q pc).toOption
  let left ← p.findProc? site.left.name
  let right ← p.findProc? site.right.name
  let cut := (Capabilities.forkCut q site left.decl right.decl).2.1
  let (l,r) ← pub.split cut reader
  return .join q.decl.name (targets site) ks cut (.run left.decl.name 0 l []) (.run right.decl.name 0 r [])

def exit (b : Bool) (reader : Reader) : Stack → Option Cursor
  | [] => some (.done b reader)
  | k::ks => (pub.join k.cut reader k.reader).map fun held => .run k.name (if b then k.yes else k.no) held ks

def ordinary (name : String) (reader : Reader) (ks : Stack) (s : Signals) (pc : Nat) : State :=
  (.run name pc reader ks,s)

def edges (p : Checked) (q : CheckedProc) (pc : Nat) (reader : Reader) (ks : Stack) (s : Signals)
    (instr : Instr) : List State :=
  let go := ordinary q.decl.name reader ks s
  match instr with
  | .fault => [(.fault,s)]
  | .ret b => (exit b reader ks).toList.map (·,s)
  | .jump j => [go j]
  | .step .joinStart _ n =>
    (if (q.decl.body[pc]?.getD default).totalFork then [] else [go n]) ++ (launch p q pc reader ks).toList.map (·,s)
  | .step (.call child _ _ ws) y n =>
    let replies := if (p.findProc? child).any (·.decl.nativeLeaf.isSome) then [go y,go n] else []
    (if ws.isEmpty then [] else [go n]) ++ replies ++ (enter p q pc child reader ks y n).toList.map (·,s)
  | .step (.protocol op) y n =>
    (exchange op reader s).map fun (b,x,g) => ordinary q.decl.name x ks g (if b then y else n)
  | .step _ y n => [go y,go n]

def settle (name : String) (pc : Targets) (ks : Stack) (cut : Cut) : Cursor → Cursor → Option Cursor
  | .fault, _ | _, .fault => some .fault
  | .done l x, .done r y => (pub.join cut x y).map fun held => .run name (pc.pc l r) held ks
  | _,_ => none

def moves (p : Checked) (s : Signals) : Cursor → List State
  | .run name pc r ks =>
    (bodies p name).flatMap fun q => edges p q pc r ks s (q.code[pc]?.getD default)
  | .join name pc ks cut l r =>
    (settle name pc ks cut l r).toList.map (·,s) ++
      (moves p s l).map (fun (u,v) => (.join name pc ks cut u r,v)) ++
      (moves p s r).map (fun (u,v) => (.join name pc ks cut l u,v))
  | _ => []

theorem runEdges {q : CheckedProc} (known : q ∈ p.procs) (ran : st ∈ edges p q pc r ks s q.code[pc]!) :
    st ∈ moves p s (.run q.decl.name pc r ks) := by
  rw [moves]
  refine List.mem_flatMap.mpr ⟨q,listed known,?_⟩
  simpa only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] using ran

theorem selectedLeft (h : (x,v) ∈ moves p s l) :
    (.join name pc ks cut x r,v) ∈ moves p s (.join name pc ks cut l r) := by
  rw [moves]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩))

theorem selectedRight (h : (x,v) ∈ moves p s r) :
    (.join name pc ks cut l x,v) ∈ moves p s (.join name pc ks cut l r) := by
  rw [moves]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩)

theorem settled (h : settle name pc ks cut l r = some x) :
    (x,s) ∈ moves p s (.join name pc ks cut l r) := by
  rw [moves,h]
  exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)

end Vive.Core.Reference.Interleaving.Waiting.Network
