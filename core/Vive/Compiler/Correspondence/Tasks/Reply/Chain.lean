-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Reply.Projection
import Vive.Compiler.Correspondence.Tasks.Partition.Tree

namespace Vive.Compiler.Correspondence.Tasks.Reply
open Core Reference

open Partition (Tree Gate)

/-- The declared output words follow the inputs in a selected
    worker's frame. Keep their names to check the physical ABI. -/
structure Signature where
  inputs : Nat
  names : List String

abbrev Signature.accepts (s : Signature) (q : CheckedProc) :=
  q.decl.args.length = s.inputs+s.names.length ∧ (q.decl.args.drop s.inputs).map (·.name) = s.names

structure Buffer where
  status : Option Nat
  payload : List Nat
  deriving DecidableEq

def Signature.slots (s : Signature) := List.range' s.inputs s.names.length

def Signature.buffer (s : Signature) : Buffer := ⟨none,s.slots⟩

def Buffer.empty : Buffer := ⟨none,[]⟩

def Buffer.layout (b : Buffer) (next : Signature) : Layout :=
  ⟨b.status,b.payload,next.slots⟩

def Layout.buffer (s : Layout) (n : Nat) : Buffer :=
  ⟨some (n-s.width),List.range' (n-s.width+1) (s.first.length+s.second.length)⟩

theorem Layout.representation (s : Layout) : s.ports n = (n-s.width) :: (s.buffer n).payload := by
  unfold ports buffer
  have eq : s.width = s.first.length + s.second.length + 1 := by unfold width; omega
  rw [eq]
  rfl

/-- The terminal foreground or idle, followed outward by the
    payloads of successively earlier children. Each node checks
    the incoming worker ABI and all five result projections. -/
inductive Chain {p : Checked} {dir : Bool} : {jobs : List Partition.Job} → {fore : Option Partition.Job} → {q : CheckedProc} → {n : Nat} →
    (tree : Tree p dir jobs fore q n) → List Signature → Option Signature → Buffer → Type where
  | idle : Chain (.idle at_) [] none .empty
  | front (ok : Signature.accepts s q) : Chain (.front (q := q) name) [] (some s) s.buffer
  | node (gate : Gate p q dir n) (worker : Signature.accepts s gate.child.proc)
      {tail : Tree p dir jobs fore gate.next.proc gate.site.left.slots.length}
      {name : Partition.Names job gate.child.proc} {receives : gate.site.right.slots[job.slot]? = some 1}
      {sends : Partition.Sends gate.site.left.slots (Partition.rootSlot jobs fore)}
      {cuts : Partition.Passes gate.site.left.slots jobs.length}
      (more_ : Chain tail later fore_ contents)
      (reply : Projection gate (Buffer.layout contents s)) :
      Chain (.more gate name receives sends cuts tail) (s :: later) fore_
        ((contents.layout s).buffer (n+2))

def validate (tree : Tree p dir jobs fore q n) (children : List Signature) (foreground : Option Signature) :
    Result ((buffer : Buffer) × Chain tree children foreground buffer) :=
  match tree,children,foreground with
  | .idle _,[],none => .ok ⟨.empty,.idle⟩
  | .front _,[],some s =>
    if ok : s.accepts q then .ok ⟨_,.front ok⟩ else .error "foreground result ABI mismatch"
  | .more gate _ _ _ _ next,child::cs,f => do
    if ok : child.accepts gate.child.proc then
      let ⟨buf,tail⟩ ← validate next cs f
      let reply ← projection gate (buf.layout child)
      return ⟨_,.node gate ok tail reply⟩
    throw "child result ABI mismatch"
  | _,_,_ => .error "task reply tree differs from source scopes"

end Vive.Compiler.Correspondence.Tasks.Reply
