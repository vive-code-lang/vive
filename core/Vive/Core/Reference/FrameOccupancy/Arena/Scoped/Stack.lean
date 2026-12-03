-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Sites

namespace Vive.Core.Reference.Ownership.Arena.Scoped
open Machine Interleaving
open Scheduler (Activation)

variable {c : Arena.Certificate src p entry} {a : Activation} {q : CheckedProc}

def pile : List Continuation → Counts
  | [] => nothing
  | k::ks => plus (count k.caller.proc.decl k.caller.slots) (pile ks)

def worker (f : Frame) (ks : List Continuation) := plus (count f.proc.decl f.slots) (pile ks)

def live (q : CheckedProc) : Next → Counts
  | .next f ks _ => worker f ks
  | .stop (.returned _ slots) _ => count q.decl slots
  | .stop (.fault _) _ => nothing

/-- Every suspended caller, along with the rest of the exterior, owns
    the backing of each loan that it retained. -/
def Stack : List Continuation → Counts → Prop
  | [], other => Backed other
  | k::ks, other => Backed (plus (pile (k::ks)) other) ∧ Stack ks other

theorem Stack.backed (h : Stack ks other) : Backed (plus (pile ks) other) := by
  cases ks with
  | nil => simpa [pile,Stack] using h
  | cons _ _ => exact h.1

theorem Stack.shift (h : Stack ks other) (changed : Shift other later (pile ks)) : Stack ks later := by
  induction ks with
  | nil => exact changed.backed h
  | cons k ks ih =>
    refine ⟨?_,ih h.2 (changed.narrow (.right _ _))⟩
    rw [plus_comm]
    exact changed _ (fun _ => Nat.le_refl _) (by rw [plus_comm]; exact h.1)

def Continues (exterior : Counts) : Next → Prop
  | .next _ ks _ => Stack ks exterior
  | .stop .. => Backed exterior

theorem Certificate.requires (law : Certificate c) (here : Active c policy q args a supply)
    (valid : Ledger tags m (plus (worker a.frame a.stack) exterior)) (chain : Stack a.stack exterior) :
    Requires tags a.frame m := by
  intro op _ _ site
  obtain ⟨_,_,seen,rule⟩ := law.operation here site
  rw [worker,plus_assoc] at valid
  exact valid.access chain.backed seen rule

private theorem restored (law : Certificate c) (now : Active c policy q args a supply)
    (site : a.frame.proc.code[a.frame.pc]? = some (.ret ok)) (stack : a.stack = k::ks)
    (valid : Ledger tags m (plus (worker a.frame a.stack) exterior)) :
    count k.caller.proc.decl (restoreArgs k.caller.slots k.args (restoreParents k.parents a.frame.slots)) =
      plus (count a.frame.proc.decl a.frame.slots) (count k.caller.proc.decl k.caller.slots) := by
  have parked := (now.now.typed now.start.valid).2 k (by simp [stack])
  obtain ⟨_,entered,room,_⟩ := parked
  have width : k.caller.slots.size = k.caller.proc.decl.slots.length := room.trans entered.1
  obtain ⟨_,here,_⟩ := now.now
  have free := (law.locals (registered law now)).exit (here.exit site)
  rw [worker,stack,pile,plus_swap,plus_assoc] at valid
  obtain ⟨_,past,_⟩ := now.past
  rw [stack] at past
  generalize eq : a.frame.proc = proc at past free ⊢
  cases past with
  | push outer _ call prep found _ =>
    have route := law.route ⟨Hosted.stays law.control now.start.proc outer,by simpa using Hosted.plain now.start.body outer⟩
      call (Checked.findProc?_eq _ _ ▸ found)
    exact route.returned (valid.closedOver (cleared _ _)) (by simpa [moveArgs_size] using width) prep free

private theorem rootAt {top : CheckedProc} (past : Provider.Current p policy supply top args f []) : f.proc = top := by
  obtain ⟨_,history,_⟩ := past
  generalize eq : f.proc = proc at history ⊢
  cases history; rfl

theorem Certificate.machine (law : Certificate c) (here : Active c policy q args a supply)
    (valid : Ledger tags m (plus (worker a.frame a.stack) exterior)) (world : Valid p.records tags m)
    (chain : Stack a.stack exterior) (ran : Machine.advance p policy a.frame a.stack m = .ok next) :
    Continues exterior next ∧ Change tags m (memory next) (worker a.frame a.stack) (live q next) exterior := by
  cases InstructionStep.observed ran with
  | fault site =>
    exact ((here.body law.control).1.ordinary _ site).elim
  | jump | refused => exact ⟨chain,.keep valid ⟨rfl,rfl⟩ rfl⟩
  | op site raw =>
    obtain ⟨_,_,seen,rule⟩ := law.operation here site
    rw [worker,plus_assoc] at valid
    have changed := valid.primitive rule seen (here.now.typed here.start.valid).1.1 world chain.backed raw
    exact ⟨chain,changed.extend⟩
  | @call n _ xs _ _ _ actual _ child site prepared lookup local_ =>
    have resolved : p.findProc? n = some child := Checked.findProc?_eq _ _ ▸ lookup
    have route := law.route (registered law here) site resolved
    obtain ⟨_,frame_,_⟩ := here.now
    obtain ⟨member,cap,_⟩ := frame_.called (child := child) site (by simp only [findProc,resolved]) prepared
    have free := (law.locals ⟨⟨n,member,resolved⟩,by simpa using local_⟩).entry cap.typed
    obtain ⟨_,_,seen,rule⟩ := law.operation here site
    have cost := route.entered (closedOver seen rule.1) prepared free
    refine ⟨⟨?_,chain⟩,.keep valid ⟨rfl,rfl⟩ ?_⟩
    · rw [worker,plus_assoc] at valid
      simpa only [pile,plus_assoc] using Captures.exterior rule seen route prepared free valid chain.backed
    · simp only [live,worker,frame,pile,cost,plus_assoc]
  | ret site =>
    cases stack : a.stack with
    | nil =>
      have atRoot := rootAt (stack ▸ here.past)
      rw [stack] at valid
      exact ⟨by simpa [stack,Stack,Continues] using chain,
        .keep valid ⟨rfl,rfl⟩ (by simp [worker,pile,live,stack,atRoot])⟩
    | cons saved ks =>
      have count_ := restored law here site stack valid
      rw [stack] at chain valid
      exact ⟨chain.2,.keep valid ⟨rfl,rfl⟩ (by simp [worker,pile,live,stack,count_,plus_assoc])⟩

theorem Certificate.providerHoldings (law : Certificate c) (now : Active c policy q args a supply)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts xs ws) y n))
    (found : findProc p name = .ok callee) (native : callee.decl.nativeLeaf = some native_) (out : Effect)
    (parents : List (Nat × ByteView)) :
    worker (Provider.resume a.frame xs parents y n out) a.stack = worker a.frame a.stack := by
  have hit := Hosted.found found
  have member := ((now.body law.control).1.calls site hit).1
  have absent := law.leaf _ ⟨_,member,hit⟩ (by simp [native])
  have route := (law.route (registered law now) site hit).1.2.1
  simp only [Linear.placed,Linear.arguments,absent,List.filter_nil,List.map_nil,List.append_nil] at route
  unfold worker
  apply congrArg (fun f => plus f (pile a.stack))
  apply unchanged
  intro i inside
  have away : i ∉ xs := by simpa using (List.mem_filter.mp (route.mem_iff.mp inside)).2
  simp only [Provider.resume]
  rw [CallInventory.value_eq_join,CallInventory.value_eq_join,Range.call_other _ _ _ _ away]

theorem Certificate.step (law : Certificate c) (here : Active c policy q args a supply)
    (valid : Ledger tags m (plus (worker a.frame a.stack) exterior)) (world : Valid p.records tags m)
    (chain : Stack a.stack exterior) (providers : Arena.Accounted p oracle)
    (ran : Provider.Step p policy oracle a.frame a.stack m host next after) :
    Continues exterior next ∧ Change tags m (memory next) (worker a.frame a.stack) (live q next) exterior := by
  cases ran with
  | ordinary ran => exact law.machine here valid world chain ran
  | foreign call =>
    cases call with
    | dispatch site _ found native reply =>
      exact ⟨chain,.keep valid (providers.2 _ _ _ _ _ _ reply) (law.providerHoldings here site found native _ _).symm⟩

end Vive.Core.Reference.Ownership.Arena.Scoped
