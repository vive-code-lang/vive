import Colang.Frontend
import Colang.LinkProgram

/-! The channel dialect uses the standard procedure/label parser and inference
pass. A `language channel` executable receives both ends of one empty one-word
FIFO from the host. Both exits must release the endpoints and any heap owners.
-/
namespace Colang.LinkFrontend

open Frontend
open LinkProgram (Ctx Op Cut Local Shared Event)

private def splitRights (words : List String) : Result (List String × Channel.Rights) := do
  let (ends, slots) := words.partition (·.startsWith "@")
  for name in ends do
    unless name == "@tx" || name == "@rx" do throw s!"unknown channel endpoint '{name}'"
  unless ends.Nodup do throw "a channel endpoint is named twice"
  if slots.contains "-" && slots != ["-"] then throw "'-' cannot be mixed with slot names"
  return (if slots == ["-"] then [] else slots, ⟨ends.contains "@tx", ends.contains "@rx"⟩)

private def signature (names : SignatureNames) : Result (Signature Ctx) := do
  let (args, entry) ← splitRights names.entry
  let (yes, success) ← splitRights names.success
  let (no, failure) ← splitRights names.failure
  let sig ← systemSignature ⟨args,yes,no⟩
  return ⟨sig.locals, (sig.entry,entry), ((sig.exits.1,success),(sig.exits.2,failure))⟩

private def cut (locals words : List String) : Result Cut := do
  let (slots, ends) ← splitRights words
  return (← systemCut locals (if slots.isEmpty then ["-"] else slots), ends)

private def primitive (locals words : List String) : Result Op := do
  let slot := fun name => nameIndex "slot" name locals
  match words with
  | ["send-word", name] => return .sendWord true (← slot name)
  | ["recv-word", name] => return .recvWord true (← slot name)
  | ["try-send-word", name] => return .sendWord false (← slot name)
  | ["try-recv-word", name] => return .recvWord false (← slot name)
  | ["close-tx"] => return .channel (.close .tx)
  | ["close-rx"] => return .channel (.close .rx)
  | ["peer-closed"] => return .channel .wasClosed
  | _ => return .system (← systemPrimitive locals words)

def dialect : Dialect Ctx Op Cut :=
  ⟨"channel", LinkProgram.rules, signature, primitive, cut⟩

abbrev Checked := Compiled LinkProgram.rules

private def closed (t : Ctx) : Prop := System.Kind.owner ∉ t.1 ∧ t.2 = {}

private instance (t : Ctx) : Decidable (closed t) := by unfold closed; infer_instance

structure Executable (p : Checked) where
  mainId : Nat
  decl : Language.Proc Ctx Op Cut
  lookup : p.core[mainId]? = some decl
  vacant : decl.entry.1 = List.replicate decl.entry.1.length .vacant
  granted : decl.entry.2 = .both
  terminal : ∀ b, closed (Language.pick decl.exits b)

def checkExecutable (p : Checked) : Result (Executable p) := do
  let some id := p.names.findIdx? (· == "main") | throw "an executable requires a 'main' procedure"
  match found : p.core[id]? with
  | none => throw "missing entry procedure"
  | some decl =>
    if empty : decl.entry.1 = List.replicate decl.entry.1.length .vacant then
      if granted : decl.entry.2 = .both then
        if exit : closed decl.exits.1 ∧ closed decl.exits.2 then
          return ⟨id, decl, found, empty, granted, fun b => by cases b <;> simp [Language.pick, exit]⟩
        else throw "main must release heap owners and close @tx and @rx on both exits"
      else throw "a channel executable receives @tx and @rx at main entry"
    else throw "main must start with vacant heap slots"

private def init (n : Nat) : Local := (System.initial n, {owned := .both})
private def emptyQueue : Shared := ((), {})

private theorem initRep {p : Checked} (e : Executable p) :
    (LinkProgram.model 1).rep (List.range e.decl.entry.1.length,Channel.Rights.both)
      e.decl.entry (init e.decl.entry.1.length) emptyQueue := by
  constructor
  · have initOk := System.initial_rep e.decl.entry.1.length
    rw [← e.vacant] at initOk
    exact initOk
  · change Channel.Fits .word .both e.decl.entry.2 {owned := .both} {}
    rw [e.granted]
    exact ⟨rfl, fun _ h => h, fun _ _ => rfl, by simp⟩

/-- The bank has a receipt for every issued identity once its return type
    contains no heap owner. -/
private theorem receipts {d : List Nat} {t : System.Ctx} {rows : System.State}
    (rep : System.Rep d t rows) (empty : System.Kind.owner ∉ t) :
    ∀ r ∈ rows, r.receipts.Perm (List.range r.next) := by
  intro r member
  have hk : r.val.kind ∈ t := by
    rw [← rep.typed]
    exact List.mem_map_of_mem (f := System.Val.kind ∘ System.Row.val) member
  have h := rep.accounted r member
  cases hv : r.val with
  | vacant | word => simpa [System.Accounted, hv, System.Val.liveEpochs] using h
  | owner epoch cells => exact False.elim (empty (by simpa [hv, System.Val.kind] using hk))

/-- The theorem runs the parser's actual instruction image. Every finite
    schedule has a non-faulting prefix. If main returns, each issued identity
    has its receipt, both endpoints are closed, and the FIFO is drained. -/
theorem executable_safe {p : Checked} (e : Executable p) (turns : List (Language.Turn Event)) :
    ∃ m g, Language.run (LinkProgram.runtime 1) p.image
      (.active e.mainId 0 (init e.decl.entry.1.length)) emptyQueue turns = some (m,g) ∧
      Channel.Valid .word 1 g.2 ∧ ∀ b x, m.result? = some (b,x) →
        (∀ r ∈ x.1, r.receipts.Perm (List.range r.next)) ∧ g.2.ends = {} ∧ g.2.pending = [] := by
  obtain ⟨m,g,ran,_,world,ret⟩ := Language.checked_run (LinkProgram.laws 1) p.admitted
    e.lookup (initRep e) (show (LinkProgram.model 1).world emptyQueue from
      ⟨True.intro, Channel.initial_valid _ _⟩) turns
  refine ⟨m,g,p.sameInstructions ▸ ran,world.2, ?_⟩
  intro b x out
  have fit := ret b x out
  obtain ⟨noOwner, noEnds⟩ := e.terminal b
  have ch := fit.2
  have tx := ch.link .tx rfl
  have rx := ch.link .rx rfl
  rw [noEnds] at tx rx
  have closedEnds : g.2.ends = {} := by
    cases ends : g.2.ends with
    | mk a z =>
      simp [ends, Channel.Rights.has] at tx rx
      simp [tx,rx]
  exact ⟨receipts fit.1 noOwner, closedEnds, world.2.drained rx⟩

/-- Consecutive scheduling turns alternate siblings. The next bit selects at a
    nested fork. A child that has returned yields its share to its sibling. -/
def choose (tick : Nat) : Language.Machine X C → List Bool
  | .calling _ _ _ _ _ child => choose tick child
  | .joining _ _ _ _ (.returned _ _) r => false :: choose tick r
  | .joining _ _ _ _ l (.returned _ _) => true :: choose tick l
  | .joining _ _ _ _ l r =>
    if tick % 2 == 0 then true :: choose (tick / 2) l else false :: choose (tick / 2) r
  | _ => []

private def summarize (steps : Nat) (b : Bool) (x : Local) (q : Channel.Queue) : String :=
  let vals := x.1.zipIdx.filterMap fun (r,i) => match r.val with
    | .word w => some s!"slot {i} = {w}" | _ => none
  let n := x.1.foldl (fun a r => a + r.receipts.length) 0
  let packets := fun (vs : List Protocol.Value) => reprStr (vs.map Protocol.Value.bits)
  String.intercalate ", " ([s!"returned {if b then "ok" else "err"} after {steps} steps",
    s!"release receipts = {n}", s!"sent {packets q.sent}", s!"received {packets q.received}",
    s!"discarded {packets q.discarded}"] ++ vals)

private def execute (image : Language.Image Op Cut) (allocate branch : Bool) :
    Nat → Nat → Language.Machine Local Cut → Shared → Result String
  | _, tick, .returned b x, g => return summarize tick b x g.2
  | 0, tick, _, _ => throw s!"execution has not returned after {tick} steps"
  | n+1, tick, m, g => do
    let turn := ⟨choose tick m, branch, (allocate,true)⟩
    let some (next,h) := Language.step (LinkProgram.runtime 1) image turn m g
      | throw "runtime fault"
    execute image allocate branch n (tick + 1) next h

def runMain (p : Checked) (allocate : Bool) (branch : Bool := true) : Result String := do
  let e ← checkExecutable p
  execute p.image allocate branch 100000 0 (.active e.mainId 0 (init e.decl.entry.1.length)) emptyQueue

end Colang.LinkFrontend
