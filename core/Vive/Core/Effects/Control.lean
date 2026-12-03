-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallFrame
import Vive.Core.Effects.Identity
import Vive.Core.Effects.Progress
import Vive.Core.Parallel.Site

/-! The interaction semantics uses physical Core slots, return addresses
    and the scheduler's own fork sites. It never consumes an inferred
    procedure summary for an available body. -/
namespace Vive.Core.Effects.Control
open Progress (Action Network)

/-- Only identity is relevant to a wait. A product can carry independently
    known handles in several fields. All other values are opaque. -/
inductive Name where
  | opaque
  | atom (id : Identity)
  | cons (field rest : Name)
  deriving Inhabited, DecidableEq, Hashable

def Name.field : Name → Nat → Name
  | .atom (.input n path), i => .atom (.input n (path ++ [i]))
  | .cons x _, 0 => x
  | .cons _ xs, i+1 => xs.field i
  | _, _ => .opaque

def Name.whole : Name → Identity
  | .atom id => id
  | _ => .unknown

abbrev Slots := Array Name

def erase (slots : Slots) (indices : List Nat) : Slots :=
  indices.foldl (fun s i => s.set! i .opaque) slots

def gather (slots : Slots) (args : List Nat) : Slots := args.toArray.map (fun i => slots[i]!)
def restore (slots : Slots) (args : List Nat) (out : Slots) : Slots :=
  args.zipIdx.foldl (fun s (i,j) => s.set! i out[j]!) slots

def keep (slots : Slots) (op : Op) (ok : Bool) : Slots :=
  slots.mapIdx fun i name => if CallFrame.keeps {} i ok op then name else .opaque

/-- Identity-preserving primitives cannot take their refusal edge. The
    other primitives contribute both exits and their distinct write sets. -/
def transport (slots : Slots) : Op → Option Slots
  | .set dst (.lit n) => some (slots.set! dst (.atom (.literal n.toNat)))
  | .set dst (.reg src) | .scalar dst (.copy src) => some (slots.set! dst slots[src]!)
  | .move src dst => some ((slots.set! src .opaque).set! dst slots[src]!)
  | .scalar dst (.project src path) | .borrow dst src path =>
    some (slots.set! dst (path.fieldsRev.foldr (fun i v => v.field i) slots[src]!))
  | .pack dst ids =>
    let product := (ids.map (fun i => slots[i]!)).foldr Name.cons .opaque
    some ((erase slots ids).set! dst product)
  | .unpack src ids =>
    some (ids.zipIdx.foldl (fun s (d,i) => s.set! d (slots[src]!.field i)) (slots.set! src .opaque))
  | _ => none

structure Frame where
  name : String
  pc : Nat
  slots : Slots
  deriving Inhabited, DecidableEq, Hashable

structure Caller where
  caller : Frame
  args : List Nat
  views : List Nat
  yes : Nat
  no : Nat
  deriving Inhabited, DecidableEq, Hashable

structure Thread where
  active : Frame
  saved : List Caller := []
  parents : List (String × Nat) := []
  deriving Inhabited, DecidableEq, Hashable

def enter (callee : CheckedProc) (args : Slots) : Frame :=
  ⟨callee.decl.name,0,args ++ Array.replicate callee.decl.locals.length .opaque⟩

def Thread.move (t : Thread) (pc : Nat) (slots : Slots := t.active.slots) :=
  {t with active := {t.active with pc,slots}}

def Thread.sites (t : Thread) := t.saved.map (fun k => (k.caller.name,k.caller.pc)) ++ t.parents

def Thread.target (p : Checked) (t : Thread) (name : String) : Result CheckedProc := do
  if name == t.active.name || t.sites.any (·.1 == name) then
    throw s!"recursive interaction through '{name}'"
  p.procedure name

def Thread.returned (t : Thread) (ok : Bool) : Action Thread :=
  match t.saved with
  | [] => .ret ok
  | k::ks =>
    let slots := restore k.caller.slots k.args (erase t.active.slots k.views)
    .silent [⟨{k.caller with pc := if ok then k.yes else k.no, slots},ks,t.parents⟩]

def Thread.call (t : Thread) (q : CheckedProc) (args : List Nat) (values : Slots)
    (yes no : Nat) (windows : List CallWindow := []) : Thread :=
  let views := windows.map (·.position)
  let saved := {t.active with slots := erase t.active.slots args}
  ⟨enter q (erase values views),⟨saved,args,views.reverse,yes,no⟩::t.saved,t.parents⟩

def Thread.worker (t : Thread) (q : CheckedProc) (args : List Nat) (pc : Nat) : Thread :=
  ⟨enter q (gather t.active.slots args),[],(t.active.name,pc)::t.sites⟩

def joined (t : Thread) (site : Parallel.Site) (a : Bool) (x : Thread) (b : Bool) (y : Thread) : Thread :=
  let parked := erase t.active.slots (site.left.slots ++ site.right.slots)
  let slots := restore parked site.left.slots x.active.slots
  t.move (site.continuation a b) (restore slots site.right.slots y.active.slots)

def resume (p : Checked) (t : Thread) (a : Bool) (x : Thread) (b : Bool) (y : Thread) : Result Thread := do
  let site ← Parallel.site (← p.procedure t.active.name) t.active.pc
  return joined t site a x b y

def issued (t : Thread) : Identity := .fresh (t.sites.map Prod.snd)

def response (q : Proc) (c : Provider) (t : Thread) (ok : Bool) : Thread :=
  let slots := q.args.toArray.mapIdx fun i slot =>
    if !q.liveOnExit ok slot then .opaque
    else if ok && c.fresh && c.slot == some i then .atom (issued t)
    else if slot.live then t.active.slots[i]! else .opaque
  t.move (if ok then 2 else 3) slots

def interaction (q : Proc) (c : Provider) (t : Thread) : Option Event := do
  let e ← c.event q [] (t.active.slots.map (one ∘ Name.whole))
  return if c.fresh then {e with resource := issued t} else e

def issue (q : Proc) (c : Provider) (t : Thread) : Result (Action Thread) := do
  let yes := response q c t true
  let no := response q c t false
  if c.wait == .immediate then return .silent [yes,no]
  let some e := interaction q c t | throw "missing provider handle"
  if e.resource == .unknown || e.mode == .unknown then throw "unknown provider handle or wait mode"
  return .act e yes no

def Thread.callback (t : Thread) (cb : CheckedProc) : Thread :=
  let args := (Array.replicate cb.decl.args.length .opaque).set! 0 t.active.slots[0]!
  t.call cb [0] args 0 0

/-- Interaction metadata used to interpret a native invocation. The
    declaration itself is the default for every compiler check. -/
abbrev Contracts := Proc → Option Provider

/-- A callback can run any number of times. Before its next invocation,
    restore the driver's context from the exit that actually ran. -/
def provider (p : Checked) (q : Proc) (t : Thread) (contracts : Contracts := Proc.providerEffect) : Result (Action Thread) := do
  let some c := contracts q | throw s!"'{q.sourceName}' has no provider interaction contract"
  match t.active.pc, q.callback with
  | 2, _ => return t.returned true
  | 3, _ => return t.returned false
  | 0, some (name,_) =>
    unless c.wait == .immediate do throw "callback and provider wait order is unspecified"
    return .silent [t.callback (← t.target p name),t.move 1]
  | _, _ => issue q c t

def primitive (t : Thread) (op : Op) (yes no : Nat) : Action Thread :=
  let slots := t.active.slots
  match transport slots op with
  | some result => .silent [t.move yes result]
  | none => .silent [t.move yes (keep slots op true),t.move no (keep slots op false)]

def instruction (p : Checked) (q : CheckedProc) (t : Thread) : Instr → Result (Action Thread)
  | .ret ok => pure (t.returned ok)
  | .jump dst => pure (.silent [t.move dst])
  | .fault => throw "fault unwind is outside the interaction model"
  | .step .joinStart .. => do
    let site ← Parallel.site q t.active.pc
    let left ← t.target p site.left.name
    let right ← t.target p site.right.name
    return .fork (t.worker left site.left.slots site.leftPC)
      (t.worker right site.right.slots site.rightYes) (t.move site.unstarted)
  | .step (.call name _ args windows) yes no => do
    let target ← t.target p name
    let next := t.call target args (gather t.active.slots args) yes no windows
    return .silent (if windows.isEmpty then [next] else [next,t.move no])
  | .step (.protocol _) .. | .step .choice .. => throw "external protocol choice"
  | .step op yes no => pure (primitive t op yes no)

def observe (p : Checked) (t : Thread) (contracts : Contracts := Proc.providerEffect) : Result (Action Thread) := do
  let q ← p.procedure t.active.name
  if q.decl.nativeLeaf.isSome then return ← provider p q.decl t contracts
  let some op := q.code[t.active.pc]? | throw "missing instruction"
  instruction p q t op

def initial (q : CheckedProc) : Slots :=
  q.decl.args.toArray.mapIdx fun i a => if a.live then .atom (.input i []) else .opaque

def network (p : Checked) (q : CheckedProc) (contracts : Contracts := Proc.providerEffect) : Network Thread where
  start := {active := enter q (initial q)}
  head t := match observe p t contracts with
    | .ok a => a
    | .error msg => .unknown msg
  resume := resume p

structure Certificate (p : Checked) (entry : String) (contracts : Contracts := Proc.providerEffect) where
  proc : CheckedProc
  found : p.procedure entry = .ok proc
  closed : Progress.certify (network p proc contracts) = .ok ()

def certify (p : Checked) (entry : String) (contracts : Contracts := Proc.providerEffect) : Result (Certificate p entry contracts) :=
  match found : p.procedure entry with
  | .error why => .error why
  | .ok q => match ok : Progress.certify (network p q contracts) with
    | .error why => .error why
    | .ok () => .ok ⟨q,found,ok⟩

end Vive.Core.Effects.Control
