-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Consumption
import Vive.Compiler.Correspondence.Lifetimes
import Vive.Compiler.Correspondence.Checkpoints
import Vive.Core.Reference.SlotTransfer

namespace Vive.Compiler.Correspondence.Framed.TaskDuty
open Core Reference Analysis.ListCounts
open Frame.Order (Actual Event Performs invocation)

/-- A caller and the child positions that supply its outputs. -/
structure Relay (g : Checked) (q : CheckedProc) (xs : List Nat) where
  name : String
  args : List Nat
  worker : CheckedProc
  found : g.findProc? name = some worker
  ordinary : worker.decl.nativeLeaf = none
  arity : args.length = worker.decl.args.length
  ports : ∀ i ∈ xs, i < q.decl.slots.length ∧ Last args i (args.idxOf i)

namespace Relay
section
variable {g : Checked} {q : CheckedProc} {xs : List Nat}

def address (r : Relay g q xs) := (r.name,r.args)

def fields (r : Relay g q xs) := xs.map (r.args.idxOf ·)

def image (xs : List Nat) (s : Slots) := xs.map fun i => (liveAt s i).toOption

private theorem read_eq (s : Slots) (i : Nat) : (liveAt s i).toOption = s[i]! := by
  simp only [liveAt,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
  cases s[i]? with
  | none => rfl
  | some v => cases v <;> rfl

structure Done (g : Checked) (policy : RunPolicy) (q : CheckedProc) where
  inputs : Slots
  arity : inputs.size = q.decl.args.length
  supply : Provider.Supply
  pc : Nat
  slots : Slots
  path : Provider.History g policy supply q (entrySlots q inputs) pc slots
  ret : q.code[pc]? = some (.ret true)

def Sent (r : Relay g q xs) (s : Slots) (op : Op) (e : Event) (d : Done g policy r.worker) :=
  ∃ ts ws parents, op = .call r.name ts r.args ws ∧
    e = .returned (invocation s r.name ts r.args ws) true (restoreParents parents d.slots) ∧
    prepareCall s r.args ws = .ok (some (d.inputs,parents))

def Received (r : Relay g q xs) (t : Slots) (returned : Slots) :=
  ∀ i ∈ xs, t[i]? = some returned[r.args.idxOf i]!

theorem Received.values {r : Relay g q xs} (from_ : r.Received out slots) :
    image xs out = image r.fields slots := by
  simp only [image,fields,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro i mem
  rw [read_eq,read_eq,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,from_ i mem]
  rfl

/-- Saved window parents never replace these returned slots. -/
def plain (results args : List Nat) (windows : List CallWindow) : Bool :=
  windows.all fun w => !(args[w.position]?).any results.contains

def matchesReply (r : Relay g q xs) (op : Op) (ok : Bool) : Bool :=
  match op with
  | .call name _ args ws => ok && (name,args) == r.address && plain xs args ws
  | _ => false

theorem received {r : Relay g q xs} (hit : r.matchesReply op ok)
    (ran : Performs g q.decl policy s op event ok t) (width : s.size = q.decl.slots.length) :
    ∃ d : Done g policy r.worker, r.Sent s op event d ∧ r.Received t d.slots := by
  unfold matchesReply at hit
  split at hit
  next name ts args ws =>
    simp only [Bool.and_eq_true,beq_iff_eq,address,Prod.mk.injEq] at hit
    obtain ⟨⟨yes,rfl,rfl⟩,away⟩ := hit
    cases ran with
    | primitive bad => simp [runOp] at bad
    | scheduled bad => cases bad
    | denied _ | declined _ => contradiction
    | returned reply =>
      cases yes
      obtain ⟨inputs,parents,supply,pc,slots,prepared,run,ret,rfl⟩ := reply.worker r.found r.ordinary
      let child : Done g policy r.worker := ⟨inputs,(prepare_size prepared).trans r.arity,supply,pc,slots,run,ret⟩
      refine ⟨child,⟨ts,ws,parents,rfl,rfl,prepared⟩,?_⟩
      intro i mem
      obtain ⟨inside,last⟩ := r.ports i mem
      have intact : ∀ w ∈ ws, w.position ≠ r.args.idxOf i := by
        intro w used eq
        have sep := List.all_eq_true.mp away _ used
        simp [eq,last.1,mem] at sep
      change (SlotTransfer.restored s r.args _)[i]? = _
      rw [SlotTransfer.restored_at last (width ▸ inside),restore_plain_value prepared intact]
  · contradiction

private def whole : Op → Bool
  | .call _ _ _ [] => true
  | _ => false

private theorem Sent.start {r : Relay g q xs} {child : Done g policy r.worker} (call : r.Sent s op event child)
    (at_ : s = first ∨ whole op) (same : ∀ i ∈ r.args, s[i]! = first[i]!) :
    r.Sent first op event child := by
  rcases at_ with rfl | no
  · exact call
  obtain ⟨ts,ws,parents,rfl,ev,ready⟩ := call
  cases ws with
  | cons _ _ => contradiction
  | nil =>
    have compare := prepare_same (a:=[]) (b:=[]) same (by simp) rfl
    exact ⟨ts,[],parents,rfl,by simpa only [invocation,List.map_nil,compare] using ev,compare.symm.trans ready⟩

/-- Before a windowed call the whole preparation frame must agree.
    For a call without windows, only its arguments need to agree. -/
inductive Progress where
  | waiting (initial : Bool)
  | sent
  | lost
  deriving DecidableEq, Hashable

private def tick (r : Relay g q xs) (op : Op) (ok : Bool) : Progress → Progress
  | .waiting first =>
      if (first || whole op) && r.matchesReply op ok then .sent
      else if r.args.all (Frame.Homes.stable op) then .waiting false else .lost
  | .sent => if xs.all (Frame.Homes.stable op) then .sent else .lost
  | .lost => .lost

def flow (r : Relay g q xs) : Consumer Progress :=
  ⟨0,.waiting true,r.tick,(· == .sent)⟩

def Returns (r : Relay g q xs) := ∀ pc st, r.flow.Seen g q pc st → q.code[pc]? = some (.ret true) → st = .sent

private def Evidence (r : Relay g q xs) (policy : RunPolicy) (first s : Slots) (log : List Event) : Progress → Prop
  | .waiting init => (init = true → s = first) ∧ ∀ i ∈ r.args, s[i]! = first[i]!
  | .sent => ∃ (d : Done g policy r.worker) (e : Event) (op : Op),
      e ∈ log ∧ r.Sent first op e d ∧ image xs s = image r.fields d.slots
  | .lost => True

private theorem extend (r : Relay g q xs) (held : r.Evidence policy first s log state)
    (ran : Performs g q.decl policy s op event ok t) (width : s.size = q.decl.slots.length) :
    r.Evidence policy first t (log ++ [event]) (r.tick op ok state) := by
  have unchanged (i) (kept : Frame.Homes.stable op i) : (liveAt t i).toOption = (liveAt s i).toOption :=
    congrArg Except.toOption (Frame.Lifetime.unchanged (key:=.reg i) ran kept)
  cases state with
  | lost => trivial
  | waiting init =>
    simp only [tick]; split
    · rename_i hit
      simp only [Bool.and_eq_true,Bool.or_eq_true] at hit
      obtain ⟨d,call,got⟩ := received hit.2 ran width
      exact ⟨d,event,op,by simp,call.start (hit.1.imp_left held.1) held.2,got.values⟩
    · split
      · rename_i kept
        refine ⟨by simp,fun i used => ?_⟩
        have keep := unchanged i (List.all_eq_true.mp kept _ used)
        rw [read_eq,read_eq] at keep
        exact keep.trans (held.2 _ used)
      · trivial
  | sent =>
    simp only [tick]; split
    · rename_i kept
      obtain ⟨d,e,which,mem,call,eq⟩ := held
      refine ⟨d,e,which,List.mem_append_left _ mem,call,?_⟩
      rw [←eq]
      exact List.map_congr_left (fun i used => unchanged i (List.all_eq_true.mp kept _ used))
    · trivial

private theorem track (r : Relay g q xs) (path : Actual g q policy start pc slots events)
    (width : start.size = q.decl.slots.length) :
    ∃ st, r.flow.Seen g q pc st ∧ r.Evidence policy start slots events st := by
  induction path with
  | start => exact ⟨_,.initial,by simp [flow,Evidence]⟩
  | jump _ hit ih => obtain ⟨_,seen,sent⟩ := ih; exact ⟨_,seen.jump hit,sent⟩
  | localTransfer _ no => contradiction
  | act prior hit ran ih =>
    obtain ⟨_,seen,proof⟩ := ih
    exact ⟨_,seen.act hit ran,r.extend proof ran (prior.size.trans width)⟩

def certify (r : Relay g q xs) : Result (PLift r.Returns) := do
  let ok ← r.flow.checkAt g q (fun pc => q.code[pc]? matches some (.ret true)) "changed child inputs or missing reply"
  return ⟨fun _ _ seen ret => eq_of_beq (ok.down _ _ seen (by simp [ret]))⟩

def resolve (g : Checked) (q : CheckedProc) (fields : List Nat) (a : String × List Nat) :
    Option {r : Relay g q fields // r.address = a} :=
  let args := a.2
  match found : g.findProc? a.1 with
  | none => none
  | some w =>
    if h : w.decl.nativeLeaf = none ∧ args.length = w.decl.args.length ∧
        ∀ i ∈ fields, i < q.decl.slots.length ∧ Last args i (args.idxOf i)
    then some ⟨⟨a.1,args,w,found,h.1,h.2.1,h.2.2⟩,rfl⟩ else none

/-- The returned invocation is in the dispatcher history. Preparing
    that call from the original entry slots gives the same inputs. -/
def Carries (r : Relay g q xs) (top : Done g policy q) (child : Done g policy r.worker) :=
  ∃ events e op, Actual g q policy (entrySlots q top.inputs) top.pc top.slots events ∧
    e ∈ events ∧ r.Sent (entrySlots q top.inputs) op e child ∧ image xs top.slots = image r.fields child.slots

theorem Returns.carries {r : Relay g q xs} (v : r.Returns) (d : Done g policy q) :
    ∃ child, r.Carries d child := by
  obtain ⟨events,h⟩ := Frame.Order.traced d.path
  obtain ⟨_,seen,proof⟩ := r.track h (entrySlots_width d.arity)
  rw [v _ _ seen d.ret] at proof
  obtain ⟨child,e,op,mem,sent,same⟩ := proof
  exact ⟨child,events,e,op,h,mem,sent,same⟩

end

/-- Each intermediate reply records the call from the dispatcher's entry
    frame and the values carried into its return. -/
inductive Trail (g : Checked) (policy : RunPolicy) (generated : Proc → Bool) :
    (q : CheckedProc) → List Nat → Done g policy q → (w : CheckedProc) → List Nat → Done g policy w → Prop where
  | reached (actor : generated q.decl = false) : Trail g policy generated q xs top q xs top
  | pass (r : Relay g q xs) {child : Done g policy r.worker} (gate : generated q.decl) (sent : r.Carries top child)
      (rest : Trail g policy generated r.worker r.fields child w ys last) :
      Trail g policy generated q xs top w ys last

theorem Trail.values (h : Trail g policy generated q xs start w ys last) :
    image xs start.slots = image ys last.slots := by
  induction h with
  | reached => rfl
  | pass _ _ sent _ ih =>
    obtain ⟨_,_,_,_,_,_,same⟩ := sent
    exact same.trans ih

def fresh (q : CheckedProc) (keys : List Nat) :=
  keys.all fun i => (q.decl.args[i]?).any q.decl.isFreshSuccessResult

/-- Each successful history of this dispatcher leads to the same
    worker and ordered list of result positions. -/
def Origin (g : Checked) (generated : Proc → Bool) (q : CheckedProc) (xs : List Nat) :=
  ∃ target fields, fresh target fields ∧
    ∀ policy (d : Done g policy q), ∃ child, Trail g policy generated q xs d target fields child

private def link? (g : Checked) (q : CheckedProc) (xs : List Nat) : Option (Relay g q xs) :=
  q.code.findSome? fun
    | .step (.call name _ args _) _ _ =>
        if xs.all args.contains then (resolve g q xs (name,args)).map Subtype.val else none
    | _ => none

/-- Follow the actual result positions until they leave the parent’s dispatcher family. -/
def follow (g : Checked) (generated : Proc → Bool) (q : CheckedProc) (xs : List Nat) :
    Nat → Result (PLift (Origin g generated q xs))
  | 0 => .error "cyclic task dispatch"
  | fuel+1 => do
    if gate : generated q.decl then
      let some r := link? g q xs | throw "no child supplies these result positions"
      let checked ← r.certify
      let lower ← follow g generated r.worker r.fields fuel
      return ⟨by
        obtain ⟨target,keys,fresh_,passed⟩ := lower.down
        refine ⟨target,keys,fresh_,fun policy start => ?_⟩
        obtain ⟨d,link⟩ := checked.down.carries start
        obtain ⟨last,past⟩ := passed policy d
        exact ⟨last,.pass r gate link past⟩⟩
    else if output : fresh q xs then
      return ⟨⟨q,xs,output,fun _ top => ⟨top,.reached (Bool.eq_false_iff.mpr gate)⟩⟩⟩
    else throw "missing worker result"

end Relay

end Vive.Compiler.Correspondence.Framed.TaskDuty
