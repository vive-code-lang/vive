-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.OctetLifetime.Progress

namespace Vive.Core.Reference.OctetLifetime
open Counts Machine
open Interleaving.Hosted (SameSlots)
variable {p : Checked} {q : CheckedProc} {f : Frame} {live : Counts} {args out : Slots} {post : Slots → Prop}

def resident (f : Frame) := locals f.proc f.slots (active f.proc f.pc)

structure Ready (p : Checked) (f : Frame) : Prop where
  body : Body p f.proc
  width : f.slots.size = f.proc.decl.slots.length
  bindings : Holds f.proc f.slots (active f.proc f.pc)

def resume (k : Continuation) (tag : Bool) (slots : Slots) : Frame :=
  { k.caller with pc := if tag then k.yes else k.no, slots := restoreArgs k.caller.slots k.args (restoreParents k.parents slots) }

/-- A suspended caller holds its own credits. When a callee returns
    the incoming descriptors it can reinstall its whole views, even
    when preflight gave the callee several distinct windows. -/
def stack (p : Checked) (post : Slots → Prop) : List Continuation → Counts → Bool → Slots → Prop
  | [],reserved,_,slots => reserved = empty ∧ post slots
  | k :: tail,reserved,tag,slots =>
    let f := resume k tag slots
    Ready p f ∧ ∃ hidden, reserved = add (resident f) hidden ∧
      ∀ tag slots, SameSlots f.proc f.slots slots → stack p post tail hidden tag slots

def State (p : Checked) (post : Slots → Prop) (f : Frame) (ks : List Continuation) (live : Counts) :=
  Ready p f ∧ ∃ hidden, live = add (resident f) hidden ∧ ∀ tag slots, SameSlots f.proc f.slots slots → stack p post ks hidden tag slots

theorem State.local (state : State p post f ks live) (inv : Inventory base m live) :
    ∃ hidden, Inventory (add base hidden) m (resident f) := by
  obtain ⟨_,hidden,rfl,_⟩ := state
  exact ⟨hidden,inv.focus⟩

theorem State.keep (state : State p post f ks live) (width : out.size = f.slots.size)
    (same : active f.proc f.pc = active f.proc next) (kept : Same f.proc (active f.proc f.pc) f.slots out) :
    State p post {f with pc := next,slots := out} ks live := by
  obtain ⟨ok,hidden,total,rest⟩ := state
  refine ⟨⟨ok.body,width.trans ok.width,?_⟩,hidden,?_,fun tag slots after => rest tag slots (kept.input.trans after)⟩
  · change Holds f.proc out (active f.proc next)
    rw [←same]
    exact ok.bindings.transfer kept
  · simpa [resident,←same,kept.locals] using total

theorem State.begin (shape : Body p q) (arity : args.size = q.decl.args.length)
    (finish : ∀ tag slots, SameSlots q args slots → stack p post ks live tag slots) :
    State p post (Machine.frame q args) ks live := by
  have entry : active q 0 = [] := shape.1
  refine ⟨⟨shape,?_,?_⟩,live,?_,fun tag slots h => finish tag slots ((SameSlots.entry arity).trans h)⟩
  · simp [Machine.frame,entrySlots,arity,Proc.slots]
  · simp [Machine.frame,entry,Holds]
  · simp [resident,Machine.frame,entry,locals,empty_add]

theorem State.start (shape : Body p q) (arity : args.size = q.decl.args.length) :
    State p (SameSlots q args) (Machine.frame q args) [] empty :=
  .begin shape arity (fun _ _ h => ⟨rfl,h⟩)

theorem State.leave (state : State p post f ks live) (site : f.proc.code[f.pc]? = some (.ret tag)) :
    stack p post ks live tag f.slots := by
  obtain ⟨ok,hidden,rfl,rest⟩ := state
  simp only [resident,ok.body.done site,locals,empty_add]
  exact rest _ _ SameSlots.refl

theorem State.rejoin (state : State p post f ks live) (site : f.proc.code[f.pc]? = some (.step (.call name ts ids ws) y n))
    (found : Machine.findProc p name = .ok child) (preflight : prepareCall f.slots ids ws = .ok (some (actual,parents)))
    (returned : SameSlots child actual out) (tag : Bool) :
    State p post (resume ⟨{f with slots := moveArgs f.slots ids},ids,parents,y,n⟩ tag out) ks live := by
  obtain ⟨edge,keep⟩ := steady (op := .call name ts ids ws) rfl (state.1.body.edge site tag)
  exact state.keep (by simp [restoreArgs_size,moveArgs_size]) edge (receive keep found preflight returned)

theorem State.enter (state : State p post f ks live) (all : Covers p) (site : f.proc.code[f.pc]? = some (.step (.call name ts ids ws) y n))
    (found : Machine.findProc p name = .ok child) (preflight : prepareCall f.slots ids ws = .ok (some (actual,parents))) :
    State p post (Machine.frame child actual) (⟨{f with slots := moveArgs f.slots ids},ids,parents,y,n⟩ :: ks) live := by
  have origin := all.body (Interleaving.Hosted.found found)
  exact .begin origin ((prepare_size preflight).trans (state.1.body.arity site found))
    (fun tag _ kept => state.rejoin site found preflight kept tag)

theorem State.primitive (state : State p post f ks live) (inv : Inventory base m live)
    (site : f.proc.code[f.pc]? = some (.step op y n)) (ran : runOp policy f.slots m op = .ok effect) :
    ∃ credits, State p post {f with pc := if effect.ok then y else n,slots := effect.slots} ks credits ∧
      Inventory base effect.mem credits := by
  obtain ⟨ok,hidden,rfl,rest⟩ := state
  have law := ok.body.edge site effect.ok
  obtain ⟨keep,bound,after⟩ := OctetLifetime.primitive ok.width ok.bindings inv.focus (active_nodup ..) (active_nodup ..) law ran
  exact ⟨_,⟨⟨ok.body,(run_size ran).trans ok.width,bound⟩,hidden,rfl,fun tag _ h => rest tag _ (keep.trans h)⟩,after.join⟩

end Vive.Core.Reference.OctetLifetime
