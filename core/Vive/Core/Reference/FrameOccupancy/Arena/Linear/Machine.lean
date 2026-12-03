-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Linear.Sites
import Vive.Core.Reference.FrameOccupancy.Arena.Execution

namespace Vive.Core.Reference.Ownership.Arena.Linear
open Machine
open Interleaving
open Scheduler (Activation)

variable {c : Arena.Certificate src p entry} {a : Activation} {q : CheckedProc}

def live (q : CheckedProc) : Next → Counts
  | .next f ks _ => worker f ks
  | .stop (.returned _ slots) _ => count q.decl slots
  | .stop (.fault _) _ => nothing

theorem splitWorker (f : Frame) (ks : List Continuation) (other : Counts) :
    plus (worker f ks) other = plus (count f.proc.decl f.slots) (plus (pile ks) other) := by
  funext a k; simp [worker,plus,Nat.add_assoc]

theorem Certificate.required (law : Certificate c) (here : Active c policy q args a supply)
    (valid : Ledger stage mem (plus (worker a.frame a.stack) other)) (alone : Alone law.issuers q.decl other) :
    Requires (fun _ => law.ty) a.frame mem := by
  intro op _ _ site
  obtain ⟨_,_,seen,rule⟩ := law.operation here site
  rw [rule.1]
  rw [splitWorker] at valid
  exact valid.access (law.alone here alone) seen rule.2 _

private theorem restored (law : Certificate c) (now : Active c policy q args a supply)
    (site : a.frame.proc.code[a.frame.pc]? = some (.ret ok))
    (stack : a.stack = k::ks) :
    count k.caller.proc.decl (restoreArgs k.caller.slots k.args (restoreParents k.parents a.frame.slots)) =
      plus (count k.caller.proc.decl k.caller.slots) (count a.frame.proc.decl a.frame.slots) := by
  have parked := (now.now.typed now.start.valid).2 k (by simp [stack])
  obtain ⟨_,entered,room,_⟩ := parked
  have width : k.caller.slots.size = k.caller.proc.decl.slots.length := room.trans entered.1
  obtain ⟨_,here,_⟩ := now.now
  have free := (law.localSlots (registered law now)).exit (here.exit site)
  obtain ⟨_,past,_⟩ := now.past
  rw [stack] at past
  generalize eq : a.frame.proc = proc at past free ⊢
  cases past with
  | push outer _ call prep found _ =>
    have route := law.route (registration law now.start outer) call (Checked.findProc?_eq _ _ ▸ found)
    exact route.returned (by simpa [moveArgs_size] using width) prep free

private theorem rootAt {top : CheckedProc} (past : Provider.Current p policy supply top args f []) : f.proc = top := by
  obtain ⟨_,history,_⟩ := past
  generalize eq : f.proc = proc at history ⊢
  cases history; rfl

theorem Certificate.machine (law : Certificate c) (here : Active c policy q args a supply)
    (valid : Ledger stage m (plus (worker a.frame a.stack) other)) (alone : Alone law.issuers q.decl other)
    (ran : Machine.advance p policy a.frame a.stack m = .ok next) :
    Change law.issuers q.decl stage (memory next) (plus (live q next) other) := by
  cases InstructionStep.observed ran with
  | fault site =>
    have impossible := ((here.body law.control).1.instruction site).2.2
    rcases impossible with h | h <;> contradiction
  | jump | refused => exact ⟨_,valid,fun _ => rfl⟩
  | op site raw =>
    obtain ⟨_,_,seen,rule⟩ := law.operation here site
    rw [splitWorker] at valid
    obtain ⟨next,after,same⟩ := valid.primitive (law.alone here alone) seen (here.now.typed here.start.valid).1.1 rule raw
    refine ⟨next,?_,fun notIssuer => same (law.nonIssuer here notIssuer)⟩
    rw [live,splitWorker]
    exact after
  | @call n _ xs _ _ _ actual _ child site prepared lookup local_ =>
    have resolved : p.findProc? n = some child := Checked.findProc?_eq _ _ ▸ lookup
    have route := law.route (registered law here) site resolved
    obtain ⟨_,frame_,_⟩ := here.now
    obtain ⟨member,cap,_⟩ := frame_.called (child := child) site (by simp only [findProc,resolved]) prepared
    have free := (law.localSlots ⟨⟨n,member,resolved⟩,by simpa using local_⟩).entry cap.typed
    have cost := route.entered prepared free
    refine ⟨_,valid.keep ⟨rfl,rfl⟩ (fun k => ?_),fun _ => rfl⟩
    simp only [live,plus,worker,pile,weight.cons,frame,cost]
    omega
  | ret site =>
    cases stack : a.stack with
    | nil =>
      have atRoot := rootAt (stack ▸ here.past)
      refine ⟨_,valid.keep ⟨rfl,rfl⟩ (fun k => ?_),fun _ => rfl⟩
      simp only [live,plus,worker,pile,stack,weight.nil,atRoot,Nat.add_zero]
    | cons saved ks =>
      have count_ := restored law here site stack
      refine ⟨_,valid.keep ⟨rfl,rfl⟩ (fun k => ?_),fun _ => rfl⟩
      simp only [live,plus,worker,pile,stack,weight.cons,count_]
      omega

/-- A provider receives no pool registers. Restoring its reply therefore
    preserves every reservation in the caller and its suspended frames. -/
theorem Certificate.provider_holdings (law : Certificate c) (now : Active c policy q args a supply)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts xs ws) y n))
    (prepared : prepareCall a.frame.slots xs ws = .ok (some (actual,parents)))
    (found : findProc p name = .ok callee) (native : callee.decl.nativeLeaf = some native_) (out : Effect) :
    worker (Provider.resume a.frame xs parents y n out) a.stack = worker a.frame a.stack := by
  have hit := Hosted.found found
  have member := ((now.body law.control).1.calls site hit).1
  have absent := law.leaf _ ⟨_,member,hit⟩ (by simp [native])
  have route := law.route (registered law now) site hit
  have params : arguments callee.decl = [] := by simp [arguments,absent]
  have free : NoLocals callee.decl out.slots := by simp [NoLocals,absent]
  have placed_ := route.returned (now.now.typed now.start.valid).1.1 prepared free
  rw [route.parked params,free.zero params] at placed_
  simp only [Provider.resume,worker,placed_]
  rfl

theorem Certificate.step (law : Certificate c) (here : Active c policy q args a supply)
    (valid : Ledger stage m (plus (worker a.frame a.stack) other)) (alone : Alone law.issuers q.decl other)
    (providers : Arena.Accounted p oracle) (ran : Provider.Step p policy oracle a.frame a.stack m host next after) :
    Change law.issuers q.decl stage (memory next) (plus (live q next) other) := by
  cases ran with
  | ordinary ran => exact law.machine here valid alone ran
  | foreign call =>
    cases call with
    | dispatch site prepared found native reply =>
      rw [live,law.provider_holdings here site prepared found native]
      exact ⟨_,valid.keep (providers.2 _ _ _ _ _ _ reply) (fun _ => rfl),fun _ => rfl⟩

end Vive.Core.Reference.Ownership.Arena.Linear
