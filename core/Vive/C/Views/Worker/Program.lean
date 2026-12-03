-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Blocks
import Vive.C.Scalar.DefinitionIndex

/-! Interpret calls in a supplied unit. Each activation owns its
    local words and descriptors. The heap is shared across the
    stack. A return restores the addressed caller objects before
    taking the status-dependent continuation. -/
namespace Vive.C.Views.Program

abbrev Resolver := String → Option Worker

abbrev Index := Scalar.DefinitionIndex Parser.worker
def index (texts : List String) : Index texts := Scalar.DefinitionIndex.prepare Parser.worker texts
def resolve (texts : List String) : Resolver := (index texts).get (·.name)

theorem resolved (t : Index texts) (sym : String) : t.get (·.name) sym = resolve texts sym := by
  unfold resolve
  rw [Scalar.DefinitionIndex.first,Scalar.DefinitionIndex.first]

structure Saved where
  worker : Worker
  slots : Slots
  routes : List Call.Route
  site : Call.Site

inductive Next where
  | go (worker : Worker) (f : Frame) (stack : List Saved)
  | stop (ok : Bool) (slots : Slots) (heap : Heap)
  | undefined

def leave (ok : Bool) (slots : Slots) (heap : Heap) : List Saved → Next
  | [] => .stop ok slots heap
  | k::stack =>
    let caller := Call.restore k.slots slots k.routes
    .go k.worker ⟨k.site.toInvocation.exit ok,caller,heap⟩ stack

def enter (find : Resolver) (site : Call.Site) (caller : Worker) (s : Slots) (m : Heap) (stack : List Saved) : Option Next := do
  if ← site.rejected (lookup caller.vars s) then return .go caller ⟨site.refusal,s,m⟩ stack
  let w ← find site.symbol
  let routes ← site.routes caller.vars w.params
  let args ← Call.gather caller.vars s m routes
  return .go w (initial w args m) (⟨caller,s,routes,site⟩::stack)

def advance (find : Resolver) (w : Worker) (f : Frame) (stack : List Saved) (host : ByteIO.Host := Packed.portable) : Next :=
  match w.fetch f.label with
  | some (.call site) => (enter find site w f.slots f.heap stack).getD .undefined
  | _ => match step w f host with
    | .running f => .go w f stack
    | .returned ok s m => leave ok s m stack
    | .undefined => .undefined

def execute (find : Resolver) (fuel : Nat) (w : Worker) (f : Frame) (stack : List Saved)
    (host : ByteIO.Host := Packed.portable) : Status := match fuel with
  | 0 => .running f
  | n+1 => match advance find w f stack host with
    | .go w f stack => execute find n w f stack host
    | .stop ok s m => .returned ok s m
    | .undefined => .undefined

def invoke (texts : List String) (symbol : String) (fuel : Nat) (args : Slots) (heap : Heap)
    (host : ByteIO.Host := Packed.portable) : Status :=
  let idx := index texts
  let find := idx.get (·.name)
  match find symbol with
  | some w => execute find fuel w (initial w args heap) [] host
  | none => .undefined

end Vive.C.Views.Program
