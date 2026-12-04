-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Resources.Interactions.Ranges
import ViveProofs.Expressions.History.Paths

/-! A divergent source history follows one infinite path through its
    retained resource declarations. It can also have a finite
    public prefix before infinite silent search or a diverging
    opaque helper. In each case the selected path consumes every
    receipt in the history. -/
namespace ViveProofs.Expressions.Resources
open Vive.Core Vive.Compiler.Correspondence

namespace Interactions
open Reference Lexical.Owned.Exact
open ViveProofs.Expressions.History (Journal Span Tracked CompleteAt replay cut)
open ViveProofs.Ownership.Divergence (Busy Possible)

open History.Physical (Keeps)
variable {o : Provider.Oracle σ} {prog : Body} {t : Journal σ} {a : Paths.Focus (σ × Nat)}

def Pending (g : Checked) (policy : RunPolicy) (o : Provider.Oracle σ) (t : Journal σ) : Paths.Unbounded (σ × Nat) :=
  fun name args m h => ∃ q, Machine.findProc g name = .ok q ∧ q.decl.nativeLeaf.isSome = false ∧
    Keeps g policy o t ⟨Machine.frame q args,[],m,h⟩

private theorem selected (found : Machine.findProc g name = .ok q) (h : q.decl.nativeLeaf.isSome = false) :
    Busy g policy o name args m host ↔ ViveProofs.Divergence.Diverges g policy o ⟨Machine.frame q args,[],m,host⟩ := by
  have none : q.decl.nativeLeaf = none := by simpa using h
  simp [Busy,found,none]

theorem pending : Pending g policy o t name args m host ↔
    CompleteAt (fun k => Busy g policy (replay o k) name args m host) t host.2 := by
  constructor
  · rintro ⟨q,found,h,run⟩
    refine (CompleteAt.transfer (fun _ => selected found h)).mpr ?_
    exact run.complete
  · intro ok
    obtain ⟨q,found,h,_⟩ := ok.1
    refine ⟨q,found,h,History.Physical.complete_at.mpr ?_⟩
    exact (CompleteAt.transfer (fun _ => selected found h)).mp ok

def Seeks (p : Body) (t : Journal σ) (a : Paths.Focus (σ × Nat)) :=
  Paths.Searching p a ∧ ∀ i, (t i).isSome → i < index a

def Follows (p : Body) (g : Checked) (policy : RunPolicy) (o : Provider.Oracle σ) (t : Journal σ) (a : Paths.Focus (σ × Nat)) :=
  Tracked (tick p g policy o t) index t a ∨
    ∃ events b, Paths.Walk (move p g policy o t) a events b ∧ (Seeks p t b ∨ Paths.Outside p (Pending g policy o t) b)

def Forever (p : Body) (g : Checked) (policy : RunPolicy) (o : Provider.Oracle σ) (t : Journal σ) :=
  Paths.Diverges p (supply p g policy o t) (Busy g policy (replay o t))

theorem Follows.forever (h : Follows prog g policy o t a) : Forever prog g policy o t a := by
  rcases h with run | ⟨events,b,run,search | ⟨n,xs,req,none,d⟩⟩
  · exact .inl run.infinite
  · exact .inr ⟨events,b,run,.inl search.1⟩
  · exact .inr ⟨events,b,run,.inr ⟨n,xs,req,none,(pending.mp d).1⟩⟩

theorem realize (h : CompleteAt (fun k => Forever prog g policy o k a) t (index a)) : Follows prog g policy o t a := by
  rcases h with ⟨run,complete⟩
  rcases run with path|⟨events,b,moves,end_⟩
  · exact .inl (Tracked.from_cut clips ⟨path,fun i ge seen inf => complete i ge seen (.inl inf)⟩)
  have span := traversed moves
  refine .inr ⟨events,b,moves,?_⟩
  have precise (i) (ge : index b ≤ i) (seen : (t i).isSome) :
      ¬(Paths.Searching prog b ∨ Paths.Outside prog (Busy g policy (replay o (cut t i))) b) :=
    fun stop => complete i (Nat.le_trans span.ordered ge) seen (.inr ⟨events,b,span.through ge,stop⟩)
  rcases end_ with search|⟨n,xs,req,none,d⟩
  · refine .inl ⟨search,fun i seen => ?_⟩
    by_cases ok : i < index b
    · exact ok
    exact (precise i (by omega) seen (.inl search)).elim
  · refine .inr ⟨n,xs,req,none,pending.mpr ⟨d,?_⟩⟩
    intro i ge seen busy
    exact precise i ge seen (.inr ⟨n,xs,req,none,busy⟩)

end Interactions

end ViveProofs.Expressions.Resources
