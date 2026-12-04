-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Scalar.Obligations
import ViveProofs.Inputs.Execution
import Vive.Core.Reference.Provider.Simulation
import Vive.Core.Reference.Provider.Replay

/-! The language-level permission preserves the scalar slot on
    the actual provider machine. A native call owes a promise only
    on the protected arguments that reach it. -/
namespace ViveProofs.Inputs.Scalar
open Vive.Core Reference
open ScalarInputs (Formal)

def Promised (g : Checked) (root : Formal) : Provider.Supply :=
  fun d xs _ ys => ∀ i, Flow g root (d.name,i) → Promise d i → ys[i]? = xs[i]?

def Supplied (g : Checked) (o : Provider.Oracle σ) (root : Formal) := Provider.Supplies g o (Promised g root)

theorem local_supplied (ok : Local g root) (o : Provider.Oracle σ) : Supplied g o root :=
  fun n q leaf found native xs m state out next result i path _ =>
    ok.supplies o n q leaf found native xs m state out next result i path

private theorem named {g : Checked} (f : g.findProc? n = some q) : q.decl.name = n := by
  rw [Checked.findProc?_eq] at f
  exact eq_of_beq (List.find?_some (p := fun x : CheckedProc => x.decl.name == n) f)

def Maintains (g : Checked) (root : Formal) (a : Available) : Provider.Invariant :=
  fun q xs _ ys => g.findProc? q.decl.name = some q ∧ q.decl.nativeLeaf = none ∧
    ∀ i, Flow g root (q.decl.name,i) → a (q.decl.name,i) → ys[i]? = xs[i]?

private theorem start (f : g.findProc? n = some q) (ordinary : q.decl.nativeLeaf = none) :
    Maintains g root a q xs 0 xs := ⟨by rw [named f]; exact f,ordinary,fun _ _ _ => rfl⟩

private theorem at_site {g : Checked} {pc : Nat} (accept : Obligations g a) (f : Maintains g root a q xs pc ys)
    (m : a (q.decl.name,i)) (site : q.code[pc]? = some op) : Kind.word.permits a i op := by
  have e := accept.body m f.1
  rw [Accepts,f.2.1] at e
  exact e.2 _ (List.mem_of_getElem? (by simpa only [Array.getElem?_toList] using site))

private theorem transferred {g : Checked} {pc : Nat} (accept : Obligations g a) (f : Maintains g root a q xs pc ys)
    (m : a (q.decl.name,i)) (via : Flow g root (q.decl.name,i)) (site : q.code[pc]? = some (.step (.call n ts args ws) y z))
    (pos : (i,j) ∈ args.zipIdx) (child : g.findProc? n = some r) :
    Flow g root (r.decl.name,j) ∧ a (r.decl.name,j) := by
  rw [named child]
  exact ⟨via.advance f.1 site pos,(at_site accept f m site j (List.mk_mem_zipIdx_iff_getElem?.mp pos)).1⟩

theorem Obligations.simulation {g : Checked} (h : Obligations g a) (policy) (root) :
    Provider.Simulation g policy (Promised g root) (Maintains g root a) where
  jump := fun f _ => f
  op := fun f site raw => ⟨f.1,f.2.1,fun i path m => (Kind.primitive (at_site h f m site) raw).trans (f.2.2 i path m)⟩
  preflight := fun f _ _ => f
  call := by
    intro q xs pc s n ts args ws y no actual pars target prev site prep lookup local_
    rw [←Checked.findProc?_eq] at lookup
    refine ⟨start lookup (by simpa using local_),?_⟩
    rintro _ ys ⟨pc,callee,_⟩
    refine ⟨prev.1,prev.2.1,fun i path m => Eq.trans ?_ (prev.2.2 i path m)⟩
    apply Inputs.returned prep
    intro j slot
    obtain ⟨x,b⟩ := transferred h prev m path site slot lookup
    exact (callee.2.2 j x b).trans (at_entry prep slot)
  foreign := by
    intro q xs pc s n ts args ws y no actual pars target leaf tag out prev site prep lookup native promise
    rw [←Checked.findProc?_eq] at lookup
    refine ⟨prev.1,prev.2.1,fun i path m => Eq.trans ?_ (prev.2.2 i path m)⟩
    apply Inputs.returned prep
    intro j slot
    obtain ⟨x,b⟩ := transferred h prev m path site slot lookup
    apply promise _ x
    rw [named lookup] at b
    have claim := h.body b lookup
    rw [Accepts,native] at claim
    exact claim

variable {g : Checked} {q : CheckedProc} {args : Slots}

theorem Assured.current (ok : Assured g (n,i)) (read : g.findProc? n = some q) (ordinary : q.decl.nativeLeaf = none)
    (provided : Supplied g o (n,i)) (run : Provider.Prefix g policy o q args m state f [] mem final) :
    f.slots[i]? = (entrySlots q args)[i]? := by
  obtain ⟨a,yes,h⟩ := ok
  obtain ⟨_,_,_,same⟩ := (h.simulation policy _).atRoot provided (start read ordinary) run
  rw [named read] at same
  exact same i .root yes

theorem Assured.returned (ok : Assured g (n,i)) (read : g.findProc? n = some q) (ordinary : q.decl.nativeLeaf = none)
    (provided : Supplied g o (n,i))
    (run : Provider.Execution g policy o (Machine.frame q args) [] m state (.returned tag out) mem final) :
    out[i]? = (entrySlots q args)[i]? := by
  obtain ⟨a,yes,h⟩ := ok
  obtain ⟨pc,⟨_,_,same⟩,_⟩ := (h.simulation policy _).returned provided (start read ordinary) run
  rw [named read] at same
  exact same i .root yes

theorem Assured.bound (ok : Assured g (n,i)) (read : g.findProc? n = some q)
    (ordinary : q.decl.nativeLeaf = none) : i < q.decl.args.length := by
  obtain ⟨a,yes,h⟩ := ok
  have all := h.body yes read
  rw [Accepts,ordinary] at all
  exact all.bound

theorem Assured.replay (ok : Assured g (n,i)) (read : g.findProc? n = some q) (ordinary : q.decl.nativeLeaf = none)
    (arity : args.size = q.decl.args.length) (driver : Provider.Driver σ) (provided : Supplied g driver.oracle (n,i))
    (ran : (driver.run g policy fuel (Machine.frame q args) [] m state).map (·.val) = .ok (.returned tag ys,mem,host)) :
    ys[i]? = args[i]? := by
  cases h : driver.run g policy fuel (Machine.frame q args) [] m state <;> rw [h] at ran
  · cases ran
  rename_i result
  have run := result.property
  rw [show result.val = _ from Except.ok.inj ran] at run
  have ret := ok.returned read ordinary provided run
  rw [entrySlots,Array.getElem?_append_left (arity.symm ▸ ok.bound read ordinary)] at ret
  exact ret

end ViveProofs.Inputs.Scalar
