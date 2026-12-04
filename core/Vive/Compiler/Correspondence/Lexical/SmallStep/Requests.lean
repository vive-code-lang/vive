-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Conditions

/-! A request observation may descend into another worker before
    that worker returns. The descent budget counts authored helper
    entries, so transparent adapters consume no extra budget. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace SmallStep
namespace Requested
open Core Core.Reference
open Region.Reference (World Local activation actual)
def price (names : List String) (q : CheckedProc) := if q.decl.name ∈ names then 1 else 0

abbrev serial (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) := activation p policy oracle (actual p policy oracle)

inductive Finds (g : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (names : List String) (watch : Watcher σ) :
    Nat → Region.Reference.State σ → Prop
  | here (hit : directAt g policy watch x) : Finds g policy oracle names watch n x
  | pass (go : Local g policy oracle (actual g policy oracle) x [] y) (rest : Finds g policy oracle names watch n y) :
      Finds g policy oracle names watch n x
  | enter (site : f.proc.code[f.pc]? = some (.step (.call name ts regs ws) y z))
      (prep : prepareCall f.slots regs ws = .ok (some (args,parents)))
      (chosen : Machine.findProc g name = .ok q) (body : q.decl.nativeLeaf = none) (budget : price names q ≤ n)
      (more : Finds g policy oracle names watch (n-price names q) (.next (Machine.frame q args) [] m,h)) :
      Finds g policy oracle names watch n (.next f [] m,h)

def raised (g : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (names : List String) (watch : Watcher σ) (n : Nat) : SignalSet σ :=
  fun name args w => initial g watch name args w ∨ ∃ q, Machine.findProc g name = .ok q ∧ q.decl.nativeLeaf = none ∧
    price names q ≤ n ∧ Finds g policy oracle names watch (n-price names q) (.next (Machine.frame q args) [] w.1,w.2)

def atDepth (g : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (names : List String) (watch : Watcher σ) (n : Nat) :=
  flagged (raised g policy oracle names watch n) (disabled g policy)

variable {g : Checked} {policy : RunPolicy} {oracle : Provider.Oracle σ} {names : List String} {watch : Watcher σ}

theorem raised_foreign (found : Machine.findProc g name = .ok q) (leaf : q.decl.nativeLeaf = some l) :
    raised g policy oracle names watch n name args w ↔ watch l args w := by simp [raised,initial,native,found,leaf]

theorem raised_worker (found : Machine.findProc g name = .ok q) (internal : q.decl.nativeLeaf = none) :
    raised g policy oracle names watch n name args w ↔ price names q ≤ n ∧
      Finds g policy oracle names watch (n-price names q) (.next (Machine.frame q args) [] w.1,w.2) := by
  simp [raised,initial,native,found,internal]

theorem Finds.marked (h : atDepth g policy oracle names watch n x) : Finds g policy oracle names watch n x := by
  rcases h with h|h
  · rcases x with ⟨_|⟨f,ks,m⟩,t⟩ <;> try contradiction
    cases ks <;> try contradiction
    obtain ⟨_,_,_,_,_,_,_,_,site,prep,seen|⟨_,found,internal,low,call⟩⟩ := h
    · exact .here (.inl ⟨_,_,_,_,_,_,_,_,site,prep,seen⟩)
    · exact .enter site prep found internal low call
  · exact .here (.inr h)

theorem Finds.before (v : Route (serial g policy oracle) i x y) (h : Finds g policy oracle names watch n y) :
    Finds g policy oracle names watch n x := by
  have empty (tr : List Empty) : tr = [] := by cases tr with | nil => rfl | cons x _ => cases x
  unfold Route at v
  generalize eq : ([] : List Empty) = tr at v
  induction v with
  | nil => exact h
  | cons step _ rec => simp only [empty] at *; exact .pass step (rec h True.intro)

theorem Finds.located : Finds g policy oracle names watch n x ↔
    ∃ j, Detects (serial g policy oracle) (atDepth g policy oracle names watch n) j x := by
  constructor
  · intro h
    induction h with
    | here h =>
      rcases h with seen|many
      · exact ⟨1,Detects.here (.inl (raised_mono (fun _ _ _ => Or.inl) seen))⟩
      · exact ⟨1,Detects.here (.inr many)⟩
    | pass go _ rec =>
      obtain ⟨k,path⟩ := rec
      exact ⟨1+k,Detects.after (.cons go .nil) path⟩
    | enter site prep found internal low call _ =>
      exact ⟨1,Detects.here (.inl ⟨_,_,_,_,_,_,_,_,site,prep,Or.inr ⟨_,found,internal,low,call⟩⟩)⟩
  · rintro ⟨_,_,_,path,seen,_⟩
    exact before path (marked seen)

theorem Finds.transparent (found : Machine.findProc g name = .ok q) (body : q.decl.nativeLeaf = none) (fresh : q.decl.name ∉ names) :
    raised g policy oracle names watch n name args w ↔ ∃ i, Detects (serial g policy oracle)
      (atDepth g policy oracle names watch n) i (.next (Machine.frame q args) [] w.1,w.2) := by
  rw [raised_worker found body,←Finds.located]
  simp [price,fresh]

end Requested

end SmallStep

end Vive.Compiler.Correspondence.Lexical
