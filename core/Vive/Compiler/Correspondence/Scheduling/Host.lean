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
def Replies (c : Certificate p q root) (first : Driver σ) (second : Driver τ) (rel : σ → τ → Prop) :=
  ∀ {name}, name ∈ c.names → ∀ {a b}, p.findProc? name = some a → q.findProc? name = some b →
    a.decl.nativeLeaf.isSome → ∀ xs m s t, rel s t →
      Results (Answers rel) (first a.decl xs m s) (second b.decl xs m t)

/-- A driver addressed by the native binding works unchanged on either
    program. Its dispatcher is never called on a local declaration. -/
def byLeaf (d : NativeLeaf → Slots → Memory → σ → Result (Option Effect × σ)) : Driver σ :=
  fun proc args mem host => match proc.nativeLeaf with
    | some leaf => d leaf args mem host
    | none => .error "expected a foreign worker"

theorem Replies.byLeaf (cert : Certificate p q root) (d : NativeLeaf → Slots → Memory → σ → Result (Option Effect × σ)) :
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

private theorem mapped {α β γ δ : Type} {A : α → β → Prop} {B : γ → δ → Prop}
    {x : Result α} {y : Result β} {f : α → γ} {g : β → δ} (agree : Results A x y)
    (keep : ∀ a b, A a b → B (f a) (g b)) : Results B (x.map f) (y.map g) := by
  cases x <;> cases y <;> first | exact keep _ _ agree | contradiction | exact agree

variable {cert : Certificate p q root}

private theorem call_reply (pair : Activations p cert.names a b)
    (hosts : rel s t) (replies : Replies cert first second rel)
    (missL : Scheduler.active p cfg policy a w = .error e)
    (missR : Scheduler.active q cfg policy b w = .error e)
    (one : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts args windows) y k))
    (two : b.frame.proc.code[b.frame.pc]? = some (.step (.call name ts args windows) z l))
    (inside : name ∈ cert.names) (yes : Site p cert.names a.frame.proc b.frame.proc y z)
    (no : Site p cert.names a.frame.proc b.frame.proc k l) :
    Advance p cert.names (States rel) (Hosted.advance first p cfg policy a (w,s))
      (Hosted.advance second q cfg policy b (w,t)) := by
  obtain ⟨x,u,left,right,body⟩ := cert.lookup name inside
  rw [dispatch missL one left,dispatch missR two right,←pair.slots,←body.header.2.2.1]
  split
  · rename_i slots parents _ _ native
    apply mapped (replies inside left right (by simp [native]) slots w.memory s t hosts)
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
        · exact ⟨.active (.at_ no saved),rfl,hosts'⟩
        · exact ⟨.active (.at_ yes saved),rfl,hosts'⟩
  · rfl

private theorem retry (pair : Activations p cert.names a b) (hosts : rel s t)
    (replies : Replies cert first second rel)
    (missL : Scheduler.active p cfg policy a w = .error e)
    (missR : Scheduler.active q cfg policy b w = .error e) :
    Advance p cert.names (States rel) (Hosted.advance first p cfg policy a (w,s))
      (Hosted.advance second q cfg policy b (w,t)) := by
  have simple (left : ordinary a.frame.proc.code[a.frame.pc]?) (right : ordinary b.frame.proc.code[b.frame.pc]?) :
      Advance p cert.names (States rel) (Hosted.advance first p cfg policy a (w,s))
        (Hosted.advance second q cfg policy b (w,t)) := by rw [miss missL left, miss missR right]; rfl
  cases pair.site.rule with
  | @work op _ _ _ _ l r _ attrs y n =>
    unfold Call at attrs
    split at attrs
    · exact call_reply pair hosts replies missL missR l r attrs.1 y n
    · apply simple <;> simp only [l,r,ordinary] <;> split <;> simp_all
  | jump l r _ | ret l r | fault l r | fork l r _ _ _ _ _ =>
    exact simple (by rw [l]; trivial) (by rw [r]; trivial)

theorem advance (pair : Activations p cert.names a b) (hosts : rel s t)
    (replies : Replies cert first second rel) :
    Advance p cert.names (States rel) (Hosted.advance first p cfg policy a (w,s))
      (Hosted.advance second q cfg policy b (w,t)) := by
  have aligned := active (cfg := cfg) (policy := policy) (w := w) cert pair
  cases left : Scheduler.active p cfg policy a w <;> cases right : Scheduler.active q cfg policy b w <;>
    rw [left,right] at aligned <;> try contradiction
  · exact retry pair hosts replies left (by rw [right,aligned])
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

def Policies (cert : Certificate p q root) (left right : Activation → Bool) : Prop :=
  ∀ a b, Activations p cert.names a b → conditional a → left a = right b

private theorem conditional_eq (pair : Activations p names a b) : conditional a = conditional b := by
  cases pair.site.rule with
  | fork l r _ _ workers _ _ => simp [conditional,l,r,workers.2.2.2.2.2.2.1]
  | work l r notFork _ _ _ =>
    simp only [conditional,l,r]
    split <;> first | contradiction | split <;> simp_all
  | jump l r _ | ret l r | fault l r => simp [conditional,l,r]

private theorem deny_eq (pair : Activations p cert.names a b) (admit : Policies cert f g) :
    (conditional a && !(f a)) = (conditional b && !(g b)) := by
  rw [←conditional_eq pair]
  cases h : conditional a with
  | false => rfl
  | true => rw [admit a b pair h]

theorem select (pair : Activations p cert.names a b) (hosts : rel s t)
    (replies : Replies cert first second rel) (admit : Policies cert f g) :
    Advance p cert.names (States rel) (Hosted.select first p cfg policy f a (w,s))
      (Hosted.select second q cfg policy g b (w,t)) := by
  simp only [Hosted.select,metadata_eq]
  change Advance _ _ _ (if conditional a && !(f a) then _ else _) (if conditional b && !(g b) then _ else _)
  rw [deny_eq pair admit]
  split
  · apply mapped (active cert pair)
    rintro ⟨_,_⟩ ⟨_,_⟩ ⟨trees,worlds⟩
    exact ⟨trees,worlds,hosts⟩
  · exact advance pair hosts replies

theorem hostedStep (pair : Tasks p cert.names a b) (hosts : rel s t)
    (replies : Replies cert first second rel) (admit : Policies cert f g) :
    Advance p cert.names (States rel) (Hosted.step first p cfg policy tick (w,s) a f)
      (Hosted.step second q cfg policy tick (w,t) b g) :=
  pair.visit ⟨rfl,hosts⟩ (fun _ _ h => select h hosts replies admit)

/-- A common schedule preserves the entire task and world relation
    at every prefix. Both hosts may evolve through a provider wait. -/
theorem hostedRun (pair : Tasks p cert.names a b) (hosts : rel s t)
    (replies : Replies cert first second rel) (admit : ∀ tick, Policies cert (f tick) (g tick)) :
    Advance p cert.names (States rel) (Hosted.run first p cfg policy a (w,s) ticks f)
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

end Vive.Compiler.Correspondence.Scheduling
