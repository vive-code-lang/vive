-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Communication.Protocol
import ViveProofs.Concurrency.Communication.Fair
import Vive.Core.Reference.Interleaving.Waiting.Network.Completion

/-! At each state of the finite control graph, compare active
    instructions in different subtrees. Publication history and
    each worker's local reader are already represented exactly. -/
namespace ViveProofs.Concurrency.Communication
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)

open Waiting.Network (Reader Cursor cursor)
open Interference.Full (Independent)
open Hosted (focus)

structure Point where
  instruction : Instr
  reader : Reader

def points (p : Checked) : Cursor → List Point
  | .run name pc r _ => (Waiting.Network.bodies p name).filterMap (fun q => q.code[pc]?.map (fun ins => ⟨ins,r⟩))
  | .join _ _ _ _ l r => points p l ++ points p r
  | .done .. | .fault => []

def legal (p : Checked) (g : Vive.Publish.Raw 3) : Cursor → Bool
  | .join _ _ _ _ l r => legal p g l && legal p g r &&
      (points p l).all (fun x => (points p r).all fun y => pair p g x.reader y.reader x.instruction y.instruction)
  | _ => true

def compatible (p : Checked) (s : Waiting.Network.State) := legal p s.2.history s.1

private theorem included {a : Activation} (here : focus path t = some a) (member : a.frame.proc ∈ p.procs)
    (pc : a.frame.proc.code[a.frame.pc]? = some ins) :
    Point.mk ins a.held.2.1 ∈ points p (cursor t) := by
  induction path generalizing t with
  | nil =>
    cases t <;> cases here
    apply List.mem_filterMap.mpr
    exact ⟨a.frame.proc,by simp [Waiting.Network.bodies,member],by simp [pc]⟩
  | cons side _ ih =>
    cases t <;> cases side <;> try contradiction
    · exact List.mem_append_left _ (ih here)
    · exact List.mem_append_right _ (ih here)

variable {id : Nat} {p : Checked} {plan : Authority.Plan p}

private theorem holds {a : Activation} (h : Authority.Ready plan id g d q t) (here : focus path t = some a) :
    a.held.1.1 = [] := by
  induction h generalizing path with
  | active stack point =>
    cases path with
    | cons side _ => cases side <;> cases here
    | nil =>
      cases here
      obtain ⟨_,grant,_⟩ := point.state
      exact grant.rows
  | done | fault => cases path <;> first | cases here | (cases ‹Bool› <;> cases here)
  | joining _ _ _ _ l r il ir =>
    cases path <;> try contradiction
    rename_i side rest
    cases side <;> first | exact il here | exact ir here

def Located (p : Checked) (a : Activation) := a.held.1.1 = [] ∧ a.frame.proc ∈ p.procs ∧ ∃ ins, a.frame.proc.code[a.frame.pc]? = some ins

theorem located (h : Authority.Ready plan id g d q t) (tree : Hosted.Visits src p names policy root args t)
    (here : focus path t = some a) : Located p a := by
  obtain ⟨member,pc⟩ := (Interference.known tree).2 _ (Interference.present here)
  obtain ⟨name,_,found⟩ := member
  exact ⟨holds h here,List.mem_of_find?_eq_some (Checked.findProc?_eq _ _ ▸ found),_,getElem?_pos a.frame.proc.code a.frame.pc pc⟩

theorem independent {t : Task} {w : World} (good : legal p w.protocols.2.1 (cursor t))
    (typed : ∀ {path a}, focus path t = some a → Located p a) :
    Independent (productive p cfg policy) w t := by
  induction t with
  | active | returned => trivial
  | joining parent site cut l r il ir =>
    let left {path a} (h : focus path l = some a) := typed (path := false::path) h
    let right {path a} (h : focus path r = some a) := typed (path := true::path) h
    simp only [cursor,legal,Bool.and_eq_true,List.all_eq_true] at good
    refine ⟨il good.1.1 left,ir good.1.2 right,?_⟩
    intro xs ys a b x y
    obtain ⟨ar,am,_,ai⟩ := left x
    obtain ⟨br,bm,_,bi⟩ := right y
    exact pair.commutes ar br ai bi (good.2 _ (included x am ai) _ (included y bm bi))

end ViveProofs.Concurrency.Communication
