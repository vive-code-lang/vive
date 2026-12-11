-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Divergence.Matching
import ViveProofs.Surface.Traces
import Vive.Core.Reference.Provider.Interruption
import ViveProofs.Diagnostics.Linking.Frames

/-! VC-002, VC-015. In a live frame a missing provider reply or a
    reference operation with no defined transition can block execution.
    Blocking is observable at the first such instruction. -/
namespace ViveProofs.Divergence
open Vive.Core Reference Reference.Machine
open Vive.Compiler.Correspondence Alignment

/-- Some finite path ends in a live frame with no permissible step.
    Ordinary refusal and fault both have a transition. -/
inductive CanBlock (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) :
    Machine.Frame → List Continuation → Memory → σ → Prop where
  | stop (blocked : ∀ n h, ¬ Provider.Step p policy oracle f ks m state n h) :
      CanBlock p policy oracle f ks m state
  | next (first : Provider.Step p policy oracle f ks m state (.next g ls mem) host)
      (rest : CanBlock p policy oracle g ls mem host) : CanBlock p policy oracle f ks m state

/-- Observe the action that was about to run and require that neither
    the interpreter nor the provider can supply a next state. -/
def Blocked (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (last : Next) (host : σ) (pending : Option Surface.Action) : Prop :=
  match last with
  | .stop .. => False
  | .next f ks m => Surface.action f.proc.code[f.pc]? = pending ∧
      ∀ n h, ¬ Provider.Step p policy oracle f ks m host n h

def BlockedTrace (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (start : Next) (host : σ) (trace : List (Surface.Event σ)) (after : Surface.Snapshot)
    (final : σ) (pending : Option Surface.Action) : Prop :=
  ∃ last, Surface.Path p policy oracle start host trace last final ∧
    Surface.snapshot last = after ∧ Blocked p policy oracle last final pending

/-- Between two observable actions, the source can take a chain of
    jumps. If the source then blocks, a step at the target's matching
    instruction would give a step at the source by reverse alignment. -/
private theorem simulateBlocked (forward : Alignment.Certificate p q root)
    (backward : Alignment.Certificate q p root)
    (path : Surface.Path p policy oracle left host trace last final)
    (blocked : Blocked p policy oracle last final pending)
    (here : Site p q forward.names a b i j) (there : Site q p backward.names b a j i)
    (saved : Stack p q forward.names a b ks ls) (parked : Stack q p backward.names b a ls ks)
    (start : left = .next ⟨a,skip a n i,s⟩ ks m) :
    BlockedTrace q policy oracle (.next ⟨b,j,s⟩ ls m) host trace (Surface.snapshot last) final pending := by
  induction path generalizing a b i j ks ls n s m with
  | nil =>
    cases start
    have action : Action a (skip a n i) := fun dst hit => blocked.2 _ _ (jumpStep hit)
    have site := siteSkip here n
    refine ⟨.next ⟨b,head b j,s⟩ ls m, Surface.Path.prepend b.code.size .nil, ?_, ?_, ?_⟩
    · exact (Surface.snapshot_eq (.next site saved)).symm
    · exact (Surface.action_eq site action).symm.trans blocked.1
    · intro out next step
      obtain ⟨_,source,_⟩ := (siteSkip there b.code.size).advance backward.lookup parked step
        (actionTarget site action)
      rw [←actionHere here there action] at source
      exact blocked.2 _ _ source
  | step first tail ih =>
    cases start
    by_cases jump : ∃ dst, a.code[skip a n i]? = some (.jump dst)
    · obtain ⟨dst,hit⟩ := jump
      obtain ⟨rfl,rfl⟩ := stepJump hit first
      simp only [Surface.record,Surface.action,hit]
      exact ih blocked here there saved parked (n := n+1) (by rw [skipJump hit])
    have action : Action a (skip a n i) := fun dst hit => jump ⟨dst,hit⟩
    have actEq := Surface.action_eq (siteSkip here n) action
    rw [actionHere here there action] at first action
    obtain ⟨_,step,paired,rev⟩ := matchProductive forward backward here there saved parked first action
    have same := Surface.snapshot_eq paired
    cases paired with
    | stop => cases tail; contradiction
    | next site stack =>
      cases rev with
      | next reverse stack' =>
        obtain ⟨last,rest,eq,stuck⟩ := ih blocked site reverse stack stack' (n := 0) rfl
        refine ⟨last,Surface.Path.prepend b.code.size ?_,eq,stuck⟩
        simp only [Surface.record,actEq,same]
        exact Surface.Path.step step rest

/-- Bidirectional validation preserves where a finite run can get stuck.
    The pending operation, entire preceding action trace, live slots, saved
    arguments, memory and provider state agree. -/
theorem aligned_blocked_iff (forward : Alignment.Certificate p q root) (backward : Alignment.Certificate q p root)
    (local_ : (q.findProc? root).any (·.decl.nativeLeaf.isNone) = true)
    (source : p.findProc? root = some a) (selected : q.findProc? root = some b) :
    BlockedTrace p policy oracle (.next (frame a args) [] m) host trace after final pending ↔
      BlockedTrace q policy oracle (.next (frame b args) [] m) host trace after final pending := by
  obtain ⟨here,there,eq⟩ := alignedEntry forward backward local_ source selected args
  unfold frame
  rw [eq]
  constructor
  · rintro ⟨_,path,rfl,blocked⟩
    exact simulateBlocked forward backward path blocked here there .nil .nil (n := 0) rfl
  · rintro ⟨_,path,rfl,blocked⟩
    exact simulateBlocked backward forward path blocked there here .nil .nil (n := 0) rfl

theorem blockedTrace_iff {v : Selection.Validation src linked graph named root}
    (cert : Whole.Certificate catalog v)
    (source : cert.meaning.findProc? root = some a) (selected : graph.findProc? root = some b) :
    BlockedTrace cert.meaning policy oracle (.next (frame a args) [] m) host trace after final pending ↔
      BlockedTrace graph policy oracle (.next (frame b args) [] m) host trace after final pending :=
  aligned_blocked_iff cert.forward cert.backward v.local_ source selected

private theorem canBlockOfPath (path : Surface.Path p policy oracle start host trace last final)
    (blocked : Blocked p policy oracle last final pending) (live : start = .next f ks m) :
    CanBlock p policy oracle f ks m host := by
  induction path generalizing f ks m with
  | nil => cases live; exact .stop blocked.2
  | @step _ _ _ _ next _ _ _ _ first rest ih =>
    cases live
    cases next with
    | stop => cases rest; contradiction
    | next => exact .next first (ih blocked rfl)

/-- Forgetting the observations gives the ordinary may-block judgment. -/
theorem canBlock_iff_trace :
    CanBlock p policy oracle f ks m host ↔
      ∃ trace after final pending, BlockedTrace p policy oracle (.next f ks m) host trace after final pending := by
  constructor
  · intro can
    induction can with
    | stop blocked => exact ⟨[],_,_,_,_,.nil,rfl,rfl,blocked⟩
    | next first _ ih =>
      obtain ⟨_,_,_,_,_,path,rfl,blocked⟩ := ih
      exact ⟨_,_,_,_,_,.step first path,rfl,blocked⟩
  · rintro ⟨_,_,_,_,_,path,_,blocked⟩
    exact canBlockOfPath path blocked rfl

theorem aligned_canBlock_iff (forward : Alignment.Certificate p q root) (backward : Alignment.Certificate q p root)
    (local_ : (q.findProc? root).any (·.decl.nativeLeaf.isNone) = true)
    (source : p.findProc? root = some a) (selected : q.findProc? root = some b) :
    CanBlock p policy oracle (frame a args) [] m host ↔
      CanBlock q policy oracle (frame b args) [] m host := by
  simp only [canBlock_iff_trace, aligned_blocked_iff forward backward local_ source selected]

theorem canBlock_iff {v : Selection.Validation src linked graph named root}
    (cert : Whole.Certificate catalog v)
    (source : cert.meaning.findProc? root = some a) (selected : graph.findProc? root = some b) :
    CanBlock cert.meaning policy oracle (frame a args) [] m host ↔
      CanBlock graph policy oracle (frame b args) [] m host :=
  aligned_canBlock_iff cert.forward cert.backward v.local_ source selected

private theorem stalledTrace :
    Provider.Stalls p policy oracle a args mem host n k ↔
      ∃ values stack trace pending, BlockedTrace p policy oracle (.next (frame a args) [] mem) host trace (.active values stack n) k pending := by
  constructor
  · rintro ⟨f,ks,run,stall⟩
    obtain ⟨trace,path⟩ := (Surface.reaches_iff (last := .next f ks n)).mp run
    exact ⟨_,_,trace,_,_,path,rfl,rfl,fun _ _ go => stall go⟩
  · rintro ⟨_,_,_,_,last,path,same,stall⟩
    cases last with
    | stop => cases same
    | next f ks m =>
      cases same
      exact ⟨f,ks,path.reached Provider.Prefix.begin,fun {_ _} go => stall.2 _ _ go⟩

theorem aligned_stalls_iff (forward : Alignment.Certificate p q root) (backward : Alignment.Certificate q p root)
    (local_ : (q.findProc? root).any (·.decl.nativeLeaf.isNone) = true)
    (source : p.findProc? root = some a) (selected : q.findProc? root = some b) :
    Provider.Stalls p policy oracle a args m h n k ↔ Provider.Stalls q policy oracle b args m h n k := by
  simp only [stalledTrace,aligned_blocked_iff forward backward local_ source selected]

theorem linked_stalls_iff (c : Link.Certificate p q rename root mode)
    (one : p.findProc? root = some a) (two : q.findProc? (rename root) = some b) :
    Provider.Stalls p policy oracle a args m h n k ↔ Provider.Stalls q policy oracle b args m h n k := by
  have start := Diagnostics.Linking.begin c one two args
  constructor <;> rintro ⟨_,_,pre,blocked⟩
  · obtain ⟨_,_,run,cur,saved⟩ := Diagnostics.Linking.reached c.valid start pre
    refine ⟨_,_,run,?_⟩
    intro _ _ step
    obtain ⟨_,go,_⟩ := Link.provider_back c.valid cur saved step
    exact blocked go
  · obtain ⟨_,_,run,cur,saved⟩ := Diagnostics.Linking.reached_back c.valid start pre
    refine ⟨_,_,run,?_⟩
    intro _ _ step
    obtain ⟨_,go,_⟩ := Link.provider_step c.valid cur saved step
    exact blocked go

end ViveProofs.Divergence
