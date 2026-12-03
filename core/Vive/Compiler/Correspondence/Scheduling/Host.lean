-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Scheduling.Visit
import Vive.Core.Reference.Interleaving.Host

/-! A provider can return an effect, suspend the call, or reject it.
    Compare answers at corresponding native leaves with equal arguments
    and memory. Distinct hosts may store a running request differently. -/
namespace Vive.Compiler.Correspondence.Scheduling
open Core Reference Interleaving
open Scheduler (Activation Task World)
open Hosted (Driver)

variable {σ τ : Type} {rel : σ → τ → Prop} {first : Driver σ} {second : Driver τ}

abbrev States (rel : σ → τ → Prop) (s : World × σ) (t : World × τ) :=
  s.1 = t.1 ∧ rel s.2 t.2

abbrev Answers (rel : σ → τ → Prop) (s : Option Effect × σ) (t : Option Effect × τ) :=
  s.1 = t.1 ∧ rel s.2 t.2

/-- Corresponding hosts agree on the result of each selected foreign
    procedure, including when it waits. A reply can update the host state. -/
def Replies (c : Certificate p q root pace) (first : Driver σ) (second : Driver τ) (rel : σ → τ → Prop) :=
  ∀ {name}, name ∈ c.names → ∀ {a b}, p.findProc? name = some a → q.findProc? name = some b →
    a.decl.nativeLeaf.isSome → ∀ xs m s t, rel s t →
      Results (Answers rel) (first a.decl xs m s) (second b.decl xs m t)

/-- A driver addressed by the native binding works unchanged on either
    program. Its dispatcher is never called on a local declaration. -/
def byLeaf (d : NativeLeaf → Slots → Memory → σ → Result (Option Effect × σ)) : Driver σ :=
  fun proc args mem host => match proc.nativeLeaf with
    | some leaf => d leaf args mem host
    | none => .error "expected a foreign worker"

theorem Replies.byLeaf (cert : Certificate p q root pace) (d : NativeLeaf → Slots → Memory → σ → Result (Option Effect × σ)) :
    Replies cert (byLeaf d) (byLeaf d) Eq := by
  intro n inside a b l r native args m s t eq
  subst t
  obtain ⟨_,_,left,right,body⟩ := cert.lookup n inside
  cases Option.some.inj (left.symm.trans l)
  cases Option.some.inj (right.symm.trans r)
  simp only [Scheduling.byLeaf,body.header.2.2.1]
  cases b.decl.nativeLeaf
  · rfl
  · rename_i leaf
    dsimp only
    cases d leaf args m s with
    | error => rfl
    | ok => exact ⟨rfl,rfl⟩

private theorem success (ran : Scheduler.active p cfg policy a w = .ok (t,v)) :
    Hosted.advance first p cfg policy a (w,s) = .ok (t,v,s) := by
  unfold Hosted.advance Hosted.observe
  split <;> simp_all [Except.map]

private def ordinary : Option Instr → Prop
  | some (.step (.call ..) ..) => False
  | _ => True

private theorem miss {a : Activation} (ran : Scheduler.active p cfg policy a w = .error e)
    (h : ordinary a.frame.proc.code[a.frame.pc]?) : Hosted.advance first p cfg policy a (w,s) = .error e := by
  unfold Hosted.advance Hosted.observe
  split
  · simp_all
  · split <;> simp_all [ordinary,Except.map]

private def deliver (a : Activation) (w : World) (args : List Nat) (parents : List (Nat × ByteView))
    (yes no : Nat) (reply : Option Effect × σ) : Task × World × σ :=
  match reply with
  | (none,host) => (.active a,w,host)
  | (some out,host) => (.active {a with frame := Provider.resume a.frame args parents yes no out},
      {w with memory := out.mem},host)

private theorem dispatch {a : Activation} (ran : Scheduler.active p cfg policy a w = .error e)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts args windows) yes no))
    (worker : p.findProc? name = some child) :
    Hosted.advance first p cfg policy a (w,s) =
      match prepareCall a.frame.slots args windows,child.decl.nativeLeaf with
      | .ok (some (values,parents)), some _ =>
        (first child.decl values w.memory s).map (deliver a w args parents yes no)
      | _,_ => .error e := by
  have looked : Machine.findProc p name = .ok child := by simp only [Machine.findProc,worker]
  unfold Hosted.advance Hosted.observe
  dsimp only
  split
  · simp_all
  · rename_i why failure
    cases Except.error.inj (failure.symm.trans ran)
    split
    · rename_i found
      cases Option.some.inj (site.symm.trans found)
      split
      · rename_i slots parents other prepared resolved
        cases Except.ok.inj (looked.symm.trans resolved)
        split
        · split <;> simp_all only [Except.map,deliver]
        · simp_all only [Except.map]
      · rename_i denied
        split
        · rename_i prepared _
          exact (denied _ _ _ prepared looked).elim
        · rfl
    · rename_i absent
      exact (absent _ _ _ _ _ _ site).elim

private theorem delivered (event : Hosted.Activity first p cfg policy a w h t v k) :
    Hosted.advance first p cfg policy a (w,h) = .ok (t,v,k) := by
  have missing {name ts args ws yes no vals parents child leaf}
      (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts args ws) yes no))
      (prep : prepareCall a.frame.slots args ws = .ok (some (vals,parents)))
      (found : Machine.findProc p name = .ok child) (native : child.decl.nativeLeaf = some leaf) :
      ∃ e, Scheduler.active p cfg policy a w = .error e := by
    simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,prep,found,native,bind,Except.bind,pure,Except.pure,throw]
  cases event with
  | ordinary h => exact success h
  | waiting at_ prep found native done | returned at_ prep found native done =>
    obtain ⟨_,miss⟩ := missing at_ prep found native
    rw [dispatch miss at_ (by rw [Checked.findProc?_eq]; exact Interleaving.procedure found),prep,native]
    simp [done,deliver,Except.map]

/-- Each provider receipt or wait represents the selected worker's
    actual next step, including the updated provider state. -/
theorem advance_iff :
    Hosted.advance first p cfg policy a (w,h) = .ok (t,v,k) ↔ Hosted.Activity first p cfg policy a w h t v k := by
  refine ⟨?_,delivered⟩
  unfold Hosted.advance
  cases Hosted.observe first p cfg policy a w h with
  | error => intro impossible; contradiction
  | ok event =>
    obtain ⟨⟨_,_,_⟩,act⟩ := event
    intro same; cases Except.ok.inj same; exact act

section
variable {cert : Certificate p q root pace}

private theorem call_reply (pair : Activations p cert.scope a b)
    (hosts : rel s t) (replies : Replies cert first second rel)
    (missL : Scheduler.active p cfg policy a w = .error e)
    (missR : Scheduler.active q cfg policy b w = .error e)
    (one : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts args windows) y k))
    (two : b.frame.proc.code[b.frame.pc]? = some (.step (.call name ts args windows) z l))
    (inside : name ∈ cert.names) (yes : Site p cert.scope a.frame.proc b.frame.proc y z)
    (no : cert.scope.refusal (.call name ts args windows) → Site p cert.scope a.frame.proc b.frame.proc k l) :
    Advance p cert.scope (States rel) (Hosted.advance first p cfg policy a (w,s))
      (Hosted.advance second q cfg policy b (w,t)) := by
  obtain ⟨x,u,left,right,body⟩ := cert.lookup name inside
  rw [dispatch missL one left,dispatch missR two right,←pair.slots,←body.header.2.2.1]
  split
  · rename_i slots parents _ _ native
    have declined := no (cert.external left right native (body.header.2.2.1.symm.trans native))
    apply Results.map (replies inside left right (by simp [native]) slots w.memory s t hosts)
    rintro ⟨result,s'⟩ ⟨other,t'⟩ ⟨same,hosts'⟩
    change result = other at same
    subst other
    cases result with
    | none => exact ⟨.active pair,rfl,hosts'⟩
    | some out =>
      cases pair with
      | at_ _ saved =>
        unfold deliver Provider.resume
        dsimp only
        cases out.ok
        · exact ⟨.active (.at_ declined saved),rfl,hosts'⟩
        · exact ⟨.active (.at_ yes saved),rfl,hosts'⟩
  · rfl

private theorem retry (pair : Activations p cert.scope a b) (rule : Ready p cert.scope a b) (hosts : rel s t)
    (replies : Replies cert first second rel)
    (missL : Scheduler.active p cfg policy a w = .error e)
    (missR : Scheduler.active q cfg policy b w = .error e) :
    Advance p cert.scope (States rel) (Hosted.advance first p cfg policy a (w,s))
      (Hosted.advance second q cfg policy b (w,t)) := by
  have simple (left : ordinary a.frame.proc.code[a.frame.pc]?) (right : ordinary b.frame.proc.code[b.frame.pc]?) :
      Advance p cert.scope (States rel) (Hosted.advance first p cfg policy a (w,s))
        (Hosted.advance second q cfg policy b (w,t)) := by rw [miss missL left, miss missR right]; rfl
  cases rule with
  | @work op _ _ _ _ l r _ attrs y n =>
    unfold Call at attrs
    split at attrs
    · exact call_reply pair hosts replies missL missR l r attrs.1 y n
    · apply simple <;> simp only [l,r,ordinary] <;> split <;> simp_all
  | jump l r _ | ret l r | fault l r | fork l r _ _ _ _ _ =>
    exact simple (by rw [l]; trivial) (by rw [r]; trivial)

theorem advanceReady (pair : Activations p cert.scope a b) (rule : Ready p cert.scope a b) (hosts : rel s t)
    (replies : Replies cert first second rel) :
    Advance p cert.scope (States rel) (Hosted.advance first p cfg policy a (w,s))
      (Hosted.advance second q cfg policy b (w,t)) := by
  have aligned := activeReady (cfg := cfg) (policy := policy) (w := w) cert pair rule
  cases left : Scheduler.active p cfg policy a w <;> cases right : Scheduler.active q cfg policy b w <;>
    rw [left,right] at aligned <;> try contradiction
  · exact retry pair rule hosts replies left (by rw [right,aligned])
  · rename_i x y
    obtain ⟨task,next⟩ := x
    obtain ⟨other,world⟩ := y
    rw [success left,success right]
    exact ⟨aligned.1,aligned.2,hosts⟩

/-- The launch predicate is consulted only at a conditional dispatch.
    An admission policy may inspect the worker's current frame. -/
def conditional (a : Activation) :=
  (a.frame.proc.code[a.frame.pc]? matches some (.step .joinStart ..)) &&
    !(metadata a.frame.proc a.frame.pc).totalFork

def Policies (cert : Certificate p q root pace) (left right : Activation → Bool) : Prop :=
  ∀ a b, Activations p cert.scope a b → conditional a → left a = right b

private theorem conditional_eq (rule : Ready p scope a b) : conditional a = conditional b := by
  cases rule with
  | fork l r _ _ workers _ _ => simp [conditional,l,r,workers.2.2.2.2.2.2.1]
  | work l r notFork _ _ _ =>
    simp only [conditional,l,r]
    split <;> first | contradiction | split <;> simp_all
  | jump l r _ | ret l r | fault l r => simp [conditional,l,r]

private theorem deny_eq (pair : Activations p cert.scope a b) (rule : Ready p cert.scope a b) (admit : Policies cert f g) :
    (conditional a && !(f a)) = (conditional b && !(g b)) := by
  rw [←conditional_eq rule]
  cases h : conditional a with
  | false => rfl
  | true => rw [admit a b pair h]

theorem selectReady (pair : Activations p cert.scope a b) (rule : Ready p cert.scope a b) (hosts : rel s t)
    (replies : Replies cert first second rel) (admit : Policies cert f g) :
    Advance p cert.scope (States rel) (Hosted.select first p cfg policy f a (w,s))
      (Hosted.select second q cfg policy g b (w,t)) := by
  simp only [Hosted.select,metadata_eq]
  change Advance _ _ _ (if conditional a && !(f a) then _ else _) (if conditional b && !(g b) then _ else _)
  rw [deny_eq pair rule admit]
  split
  · apply Results.map (activeReady cert pair rule)
    rintro ⟨_,_⟩ ⟨_,_⟩ ⟨trees,worlds⟩
    exact ⟨trees,worlds,hosts⟩
  · exact advanceReady pair rule hosts replies

end

variable {cert : Certificate p q root}

theorem hostedStep (pair : Tasks p cert.scope a b) (hosts : rel s t)
    (replies : Replies cert first second rel) (admit : Policies cert f g) :
    Advance p cert.scope (States rel) (Hosted.step first p cfg policy tick (w,s) a f)
      (Hosted.step second q cfg policy tick (w,t) b g) :=
  pair.visit ⟨rfl,hosts⟩ (fun _ _ h => selectReady h h.site.rule hosts replies admit)

/-- A common schedule preserves the entire task and world relation
    at every prefix. Both hosts may evolve through a provider wait. -/
theorem hostedRun (pair : Tasks p cert.scope a b) (hosts : rel s t)
    (replies : Replies cert first second rel) (admit : ∀ tick, Policies cert (f tick) (g tick)) :
    Advance p cert.scope (States rel) (Hosted.run first p cfg policy a (w,s) ticks f)
      (Hosted.run second q cfg policy b (w,t) ticks g) := by
  induction ticks generalizing a b w s t with
  | nil => exact ⟨pair,rfl,hosts⟩
  | cons tick rest ih =>
    rw [Hosted.run,Hosted.run]
    apply (hostedStep pair hosts replies (admit tick)).bind
    rintro ⟨_,w,s⟩ ⟨_,v,t⟩ ⟨trees,same,hosts⟩
    change w = v at same
    subst v
    exact ih trees hosts

theorem selectedJump {launch : Activation → Bool} (hit : a.frame.proc.code[a.frame.pc]? = some (.jump dst)) :
    Hosted.select first p cfg policy launch a (w,s) =
      .ok (.active {a with frame := {a.frame with pc := dst}},w,s) := by
  simp only [Hosted.select,hit,Bool.false_and,Bool.false_eq_true,if_false]
  exact success (jump hit)

end Vive.Compiler.Correspondence.Scheduling
