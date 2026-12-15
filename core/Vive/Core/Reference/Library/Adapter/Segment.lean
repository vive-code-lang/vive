-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Proof
import Vive.Core.Reference.Library.Span

namespace Vive.Core.Reference.Library.Adapter
open Machine
variable {I W V : Type}

/-- A continuation after an ordinary instruction prefix. -/
def Leads (p : Checked) (policy : RunPolicy) (bound : Nat) (f : Machine.Frame) (m : Memory)
    (g : Machine.Frame) (atEnd : Memory) :=
  ∀ {fuel ok out final}, Returns p policy fuel g atEnd ok out final → Returns p policy (bound+fuel) f m ok out final

/-- Uniform evidence for a prefix of ordinary instructions. Earlier frames
    occur only in this proof, which the symbolic reader erases. -/
structure Progress (env : World I W V) (p : Checked) (q : CheckedProc) (f : I → Frame) (m pc : Nat)
    (out : Template W V) (final : Nat) (cost : Cost) (guardOnly : Bool) : Prop where
  span : ∀ x ks, ∃ n ≤ cost.bound (env x).units, Machine.Span p (env x).policy n
    (.next (f x) ks ((env x).memory m)) (.next (site env q pc out x) ks ((env x).memory final))
  preflight : guardOnly = true → ∀ x, Preflight (env x).policy (site env q pc out x) ((env x).memory final) →
    Preflight (env x).policy (f x) ((env x).memory m)

variable {e : World I W V} {p : Checked} {q : CheckedProc} {f : I → Frame} {m pc : Nat}

namespace Progress

theorem here (pc : Nat) (s : Template W V) : Progress e p q (site e q pc s) m pc s m ⟨0,0⟩ true :=
  ⟨fun _ _ => ⟨0,Nat.zero_le _,.nil⟩,fun _ _ r => r⟩

variable {out : Template W V} {final : Nat} {cost : Cost} {guardOnly : Bool}
variable (a : Progress e p q f m pc out final cost guardOnly)
include a

private theorem next {dst : Nat} (ran : ∀ x ks, advance p (e x).policy (site e q pc out x) ks ((e x).memory final) =
    .ok (.next (site e q dst s x) ks ((e x).memory mem))) (x : I) (ks : List Continuation) :
    ∃ n ≤ cost.next.bound (e x).units, Machine.Span p (e x).policy n (.next (f x) ks ((e x).memory m))
      (.next (site e q dst s x) ks ((e x).memory mem)) := by
  obtain ⟨n,k,path⟩ := a.span x ks
  exact ⟨n+1,by rw [Cost.next_bound]; omega,path.append (.next (ran x ks) .nil)⟩

theorem jump (h : q.code[pc]? = some (.jump dst)) :
    Progress e p q f m dst out final cost.next guardOnly :=
  ⟨a.next (by intros; simp [advance,site,h,pure,Except.pure]),
    fun ok x tail => a.preflight ok x (.jump h tail)⟩

theorem step (h : q.code[pc]? = some (.step op y n)) (effect : Effect e op out final) :
    Progress e p q f m (if effect.ok then y else n) effect.out effect.final cost.next (guardOnly && guardOp effect.ok op) :=
  ⟨a.next (fun x _ => advance_step h (effect.sound x)),fun ok x tail =>
    a.preflight (Bool.and_eq_true_iff.mp ok).1 x (.step h (Bool.and_eq_true_iff.mp ok).2 (effect.sound x) tail)⟩

theorem call (h : q.code[pc]? = some (.step (.call name types args windows) y n))
    (found : findProc p name = .ok callee) (plain : callee.decl.nativeLeaf.isSome = false)
    (b : Binding e out args windows) (w : Summary e p (entry e callee b.passed) final) (covers : args.length ≤ w.out.size) :
    Progress e p q f m (if w.ok then y else n) (b.resumed w.out) w.final (cost.call w.cost) false :=
  ⟨fun x ks => by
    obtain ⟨i,before,path⟩ := a.span x ks
    obtain ⟨j,after,run⟩ := Machine.Span.call (f:=site e q pc out x) (ks:=ks) h (b.prepare x)
      found plain (w.returns x) (b.resume x w.out covers)
    exact ⟨i+j,by rw [Cost.call_bound]; omega,path.append run⟩,by intro h; contradiction⟩

end Progress

/-- The frame and cost at a chosen instruction of the current worker. -/
structure Segment (env : World I W V) (p : Checked) (q : CheckedProc) (f : I → Frame) (m pc : Nat) where
  out : Template W V
  final : Nat
  cost : Cost
  guardOnly : Bool
  path : Progress env p q f m pc out final cost guardOnly

def Progress.segment (path : Progress e p q f m pc out final cost guarded) : Segment e p q f m pc :=
  ⟨out,final,cost,guarded,path⟩

namespace Segment

def start? (e : World I W V) (p : Checked) (q : CheckedProc) (s : Template W V) (m : Nat) :
    Option (Segment e p q (entry e q s) m 0) :=
  if h : VacantLocals q q.decl.locals.length then
    have eq : site e q 0 (s.enter q.decl.locals.length) = entry e q s := by
      funext x; simp [site,entry,Env.enter _ _ h,frame]
    some (eq ▸ (Progress.here 0 (s.enter q.decl.locals.length)).segment)
  else none

variable (a : Segment e p q f m pc)

theorem leads (x : I) : Leads p (e x).policy (a.cost.bound (e x).units) (f x) ((e x).memory m)
    (site e q pc a.out x) ((e x).memory a.final) := by
  intro fuel _ _ _ rest
  obtain ⟨n,limit,path⟩ := a.path.span x []
  exact (rest.before path.exec_eq).extend (by omega)

def ret (h : q.code[pc]? = some (.ret ok)) : Summary e p f m :=
  ⟨ok,a.out,a.final,a.cost.next,a.guardOnly,fun x => by
    dsimp only
    rw [Cost.next_bound]
    exact a.leads x ⟨_,Library.ret h,by simp [Prefix]⟩,fun g x => a.path.preflight g x (.ret h)⟩

end Segment
end Vive.Core.Reference.Library.Adapter
