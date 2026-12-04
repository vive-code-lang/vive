-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Segments.Reader

/-! Bind an interaction to the native leaf named by a checked call, with the full list of its prepared values. Advancing one turn obtains the provider reply, restores each operand and begins the next private segment. -/
namespace Vive.Core.Reference.Interleaving.Segments

open Library.Adapter (Env Template Reader)
open Scheduler (Activation World)
variable {p : Checked} {W V I : Type} {env : Library.Adapter.World I W V} {e : Env W V} {a : Activation} {w : World}

structure Call (c : Cursor p W V) (symbol : String) (input : Template W V) where
  target : ProcRef p
  types : List Ty
  args : List Nat
  yes : Nat
  no : Nat
  site : c.code = some (.step (.call target.val types args []) yes no)
  external_ : target.body.decl.nativeLeaf = some (.external symbol)
  gathered : c.current.slots.gather args = input

def call? [DecidableEq W] [DecidableEq V] (c : Cursor p W V) (symbol : String) (input : Template W V) :
    Option (Call c symbol input) :=
  match site : c.code with
  | some (.step (.call name ts args []) y n) => do
    if checked : (p.findProc? name).isSome then
      let t : ProcRef p := ⟨name,checked⟩
      match proof : t.body.decl.nativeLeaf with
      | some (.external raw) =>
        if matches_ : raw = symbol ∧ c.current.slots.gather args = input then
          return ⟨t,ts,args,y,n,site,matches_.1 ▸ proof,matches_.2⟩
        none
      | _ => none
    none
  | _ => none

variable {c : Cursor p W V} {sym : String} {input : Template W V} (v : Call c sym input)

def Call.after_ (ok : Bool) (out : Template W V) :=
  c.goto (if ok then v.yes else v.no) (c.current.slots.restore v.args out)

def Responds (d : Hosted.Driver σ) (symbol : String) (mem : Memory) (h k : σ) (input : Slots) (tag : Bool) (out : Slots) :=
  ∀ decl, decl.nativeLeaf = some (.external symbol) → d decl input mem h = .ok (some ⟨tag,out,mem⟩,k)

theorem Call.receives (ok : c.at e a) (mem : w.memory = e.memory 0)
    (reply : Responds d sym (e.memory 0) h k (e.slots input) tag (e.slots out)) :
    ∃ b, Hosted.select d p cfg e.policy permit a (w,h) = .ok (.active b,w,k) ∧ (v.after_ tag out).at e b := by
  have site := Cursor.instruction v.site ok
  have offered := reply v.target.body.decl v.external_
  rw [←mem] at offered
  obtain ⟨banks,s,staged,rfl⟩ := ok
  rw [Hosted.Invocation.selected site (prepare_empty _ _) v.target.resolve v.external_]
  have args := (e.args c.current.slots v.args).symm.trans (congrArg e.slots v.gathered)
  change (List.map (fun i => (c.actual e banks s).frame.slots[i]!) v.args).toArray = _ at args
  rw [args,offered]
  refine ⟨_,rfl,banks,s,staged,?_⟩
  simp only [after_,Cursor.goto,Cursor.actual,Point.frame,Provider.resume]
  rw [e.restore_slots _ _ _ (fun _ _ => rfl)]
  rfl

structure Request (W V : Type) where
  symbol : String
  input : Template W V
  tag : Bool
  out : Template W V

structure Pointed (env : Library.Adapter.World I W V) (head : Head p W V) (r : Request W V) where
  current : Cursor p W V
  open_ : head = .active current
  call : Call current r.symbol r.input
  next : Segment env (call.after_ r.tag r.out)

def post [DecidableEq W] [DecidableEq V] (read_ : Reader env p) (head : Head p W V) (r : Request W V) :
    Option (Pointed env head r) :=
  match head with
  | .active c => do
    let at_ ← call? c r.symbol r.input
    return ⟨c,rfl,at_,walk read_ (at_.after_ r.tag r.out)⟩
  | _ => none

def Request.replied (r : Request W V) (e : Env W V) (d : Hosted.Driver σ) (h k : σ) :=
  Responds d r.symbol (e.memory 0) h k (e.slots r.input) r.tag (e.slots r.out)

theorem Pointed.replies (r : Request W V) (z : Pointed env (p := p) head r) (ready : head.at (env x) t) (mem : w.memory = (env x).memory 0)
    (reply : r.replied (env x) d h k) :
    ∃ a b, t = .active a ∧ Hosted.select d p cfg (env x).policy permit a (w,h) = .ok (.active b,w,k) ∧
      Ready z.next.head (env x) z.next.length (.active b) := by
  rw [z.open_] at ready
  obtain ⟨a,rfl,ok⟩ := ready
  obtain ⟨b,step_,after_⟩ := z.call.receives ok mem reply
  exact ⟨a,b,rfl,step_,z.next.sound x b after_⟩

end Vive.Core.Reference.Interleaving.Segments
