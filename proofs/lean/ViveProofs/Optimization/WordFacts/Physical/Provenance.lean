-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Physical.Entry
import ViveProofs.Optimization.WordFacts.Physical.Passing
import ViveProofs.Optimization.WordFacts.Physical.Copies

namespace ViveProofs.Optimization.WordFacts.Physical
open Vive.Core SSA SSA.WordFacts

abbrev here (c : Context) (pc : Nat) := c.p.graph.sites[pc]!

def Acquires (c : Context) (plan : CallFrame.Plan) (pc : Nat) (exit : Exit) (slot : Nat)
    (key : SSA.Value) (deps : List Need) :=
  ∀ s t, Present c pc s deps → Transfer plan (here c pc) exit s t →
    ∀ x, Has t slot x → Supplied c (.from pc exit) key x

private theorem born (q : quiet c pc exit key) (addr : key = .result pc slot true)
    (access : (here c pc).instruction = .step op y n) (modeled : relevant op) (dest : writes slot op)
    (took : exit == .success) :
    Acquires c plan pc exit slot key (inputs pc (here c pc) op) := by
  intro s t prior movement x seen
  obtain ⟨_,_,_,run,ok,rfl⟩ := movement.primitive op y n access modeled
  have truth := result prior (calculates run (ok.trans took) dest seen)
  apply fresh q
  rw [addr]
  apply Origin.create
  intro ins a b at_
  cases (IR.Instruction.step.inj (access.symm.trans at_)).1
  exact truth

private theorem carriedSlot (old : source plan (here c pc) exit slot = some (.reg i)) :
    Acquires c plan pc exit slot key (sources c pc exit key i) :=
  fun _ _ prior movement _ seen => carried movement prior (movement.source old seen)

private theorem immediate (old : source plan (here c pc) exit slot = some (.lit n))
    (addr : key = .literal n) (no : quiet c pc exit key) : Acquires c plan pc exit slot key [] := by
  intro s t _ movement x seen
  have e : n = x := Except.ok.inj (movement.source old seen)
  exact fresh no (addr.symm ▸ Origin.create e.symm)

def acquire (c : Context) (plan : CallFrame.Plan) (pc : Nat) (exit : Exit) (slot : Nat) (key : SSA.Value) :
    Option {deps // Acquires c plan pc exit slot key deps} := do
  let site := here c pc
  if q : quiet c pc exit key then
    if free : unconstrained c key then return ⟨[],fun _ _ _ _ _ _ => fresh q (unbounded free)⟩
    if same : key = .result pc slot true ∧ (exit == .success) then
      match h : site.instruction with
      | .step op .. =>
        if valid : relevant op ∧ writes slot op then
          return ⟨inputs pc site op,born q same.1 h valid.1 valid.2 same.2⟩
      | _ => pure ()
  match old : source plan site exit slot with
  | some (.reg i) => return ⟨sources c pc exit key i,carriedSlot old⟩
  | some (.lit n) =>
    if check : key = .literal n ∧ quiet c pc exit key then return ⟨[],immediate old check.1 check.2⟩
    none
  | none => none

def Explains (c : Context) (plan : CallFrame.Plan) (pc : Nat) (exit : Exit) (d : Need) (deps : List Need) :=
  ∀ s t, Present c pc s deps → Transfer plan (here c pc) exit s t → d.holds c t

def named (c : Context) (plan : CallFrame.Plan) (pc : Nat) (exit : Exit) (dst slot : Nat) (key : SSA.Value) :
    Option {deps // Explains c plan pc exit (.value dst slot key) deps} := do
  if free : unconstrained c key ∧ sitePredicate c dst key = none then
    return ⟨[],fun _ _ _ _ _ _ => ⟨unbounded free.1,free.2.symm ▸ unrestricted⟩⟩
  let ⟨key,lands⟩ ← land c dst key (.from pc exit)
  let ⟨deps,get⟩ ← acquire c plan pc exit slot key
  return ⟨deps,fun _ _ prior movement x seen => lands _ (get _ _ prior movement x seen)⟩

def equal (c : Context) (plan : CallFrame.Plan) (pc : Nat) (exit : Exit) (dst : Nat) (a b : Arg) :
    Option {deps // Explains c plan pc exit (.equal dst a b) deps} :=
  if eq : a = b then some ⟨[],by subst b; exact fun _ _ _ _ => Same.self _ a⟩ else
  match l : rewind plan (here c pc) exit a,r : rewind plan (here c pc) exit b with
  | some u,some v =>
    some ⟨[.equal pc u v],fun _ _ prior tx x y lhs rhs =>
      prior _ (.head _) rfl x y (tx.rewind l lhs) (tx.rewind r rhs)⟩
  | _,_ => none

end ViveProofs.Optimization.WordFacts.Physical
