-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallSlots
import Vive.Core.Effects.Identity
import Vive.Core.Effects.Progress.Network
import Vive.Core.Parallel.Site
import Vive.Core.ScalarInputs.Forwarding

/-! The interaction semantics uses physical Core slots, return addresses
    and the scheduler's own fork sites. It never consumes an inferred
    procedure summary for an available body. -/
namespace Vive.Core.Effects.Control
open Progress (Action Network)
open CallSlots (gather restore)

/-- Only identity is relevant to a wait. A product can carry independently
    known handles in several fields. All other values are opaque. -/
inductive Name where
  | opaque
  | atom (id : Identity)
  | cons (field rest : Name)
  | empty
  | one (element : Name)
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

def keep (slots : Slots) (op : Op) (ok : Bool) : Slots :=
  match ScalarInputs.clobbers ok op with
  | some changed => erase slots changed
  | none => Array.replicate slots.size .opaque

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

/-- Interaction metadata and the expected identities in selected
    channel payloads. The declared interpretation uses only the interaction metadata. -/
structure Contracts where
  effect : Proc → Option Provider
  batches : Option (List (String × Name)) := none
  trackNames : Bool := true

instance : Coe (Proc → Option Provider) Contracts := ⟨fun effect => {effect}⟩
instance : CoeFun Contracts (fun _ => Proc → Option Provider) := ⟨Contracts.effect⟩

def Contracts.named (contracts : Contracts) (label : String) := (contracts.batches.getD []).lookup label

def Contracts.carrier (contracts : Contracts) (d : Proc) (c : Provider) := contracts.named (c.payload d [])

def payload (d : Proc) := d.args.findIdx? fun s => s.ty matches .buf _

def Contracts.incoming (contracts : Contracts) (d : Proc) (c : Provider) (i : Nat) (ok : Bool) :=
  if contracts.batches.isNone then Name.opaque else
  if ok && c.wait == .receive && payload d == some i then
    (contracts.carrier d c).getD .opaque
  else Name.opaque

def Contracts.outgoing (contracts : Contracts) (d : Proc) (c : Provider) (t : Thread) :=
  if contracts.batches.isNone || c.wait != .send then true else
  match contracts.carrier d c with
  | none => true
  | some n => (payload d).any fun i => t.active.slots[i]! == n

def response (q : Proc) (c : Provider) (t : Thread) (ok : Bool) (contracts : Contracts := Proc.providerEffect) : Thread :=
  let slots := q.args.toArray.mapIdx fun i slot =>
    if !q.liveOnExit ok slot then .opaque
    else if ok && c.fresh && c.slot == some i then .atom (issued t)
    else if slot.live then t.active.slots[i]! else contracts.incoming q c i ok
  t.move (if ok then 2 else 3) slots

def interaction (q : Proc) (c : Provider) (t : Thread) : Option Event := do
  let e ← c.event q [] (t.active.slots.map (one ∘ Name.whole))
  return if c.fresh then {e with resource := issued t} else e

def issue (q : Proc) (c : Provider) (t : Thread) (contracts : Contracts := Proc.providerEffect) : Result (Action Thread) := do
  unless contracts.outgoing q c t do throw "channel payload has no matching origin at the sender"
  let yes := response q c t true contracts
  let no := response q c t false contracts
  if c.wait == .immediate then return .silent [yes,no]
  let some e := interaction q c t | throw "missing provider handle"
  if e.resource == .unknown || e.mode == .unknown then throw "unknown provider handle or wait mode"
  return .act e yes no

def Thread.callback (t : Thread) (cb : CheckedProc) : Thread :=
  let args := (Array.replicate cb.decl.args.length .opaque).set! 0 t.active.slots[0]!
  t.call cb [0] args 0 0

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
  | _, _ => issue q c t contracts

def primitive (t : Thread) (op : Op) (yes no : Nat) (track : Bool) : Action Thread :=
  let slots := t.active.slots
  match transport slots op with
  | some result => .silent [t.move yes (if track then result else keep slots op true)]
  | none => .silent [t.move yes (keep slots op true),t.move no (keep slots op false)]

/-- When a channel carries another endpoint, track identities
    through empty and singleton buffers. Larger buffers fall back
    to the ordinary write footprint. -/
def batch (t : Thread) (op : Op) (yes no : Nat) : Option (List Thread) :=
  let s := t.active.slots
  match op with
  | .init i _ => some [t.move yes (s.set! i .empty),t.move no]
  | .put i j => match s[i]! with
    | .empty => some [t.move yes ((s.set! j .opaque).set! i (.one s[j]!)),t.move no]
    | _ => none
  | .releaseEmpty i => match s[i]! with
    | .empty => some [t.move yes (s.set! i .opaque)]
    | _ => none
  | .take i j => match s[i]! with
    | .empty => some [t.move no]
    | .one x => some [t.move yes ((s.set! i .empty).set! j x)]
    | _ => none
  | _ => none

def transfer (t : Thread) (op : Op) (yes no : Nat) (contracts : Contracts) :=
  match if contracts.batches.isNone then none else batch t op yes no with
  | some choices => Action.silent choices
  | none => primitive t op yes no contracts.trackNames

def instruction (p : Checked) (q : CheckedProc) (t : Thread) (ins : Instr) (contracts : Contracts := Proc.providerEffect) : Result (Action Thread) :=
  match ins with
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
  | .step op yes no => pure (transfer t op yes no contracts)

def observe (p : Checked) (t : Thread) (contracts : Contracts := Proc.providerEffect) : Result (Action Thread) := do
  let q ← p.procedure t.active.name
  if q.decl.nativeLeaf.isSome then return ← provider p q.decl t contracts
  let some op := q.code[t.active.pc]? | throw "missing instruction"
  instruction p q t op contracts

def initial (q : CheckedProc) (track : Bool) : Slots :=
  q.decl.args.toArray.mapIdx fun i a => if track && a.live then .atom (.input i []) else .opaque

def network (p : Checked) (q : CheckedProc) (contracts : Contracts := Proc.providerEffect) : Network Thread where
  start := {active := enter q (initial q contracts.trackNames)}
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
