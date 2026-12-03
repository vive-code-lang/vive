-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Typed

namespace Vive.Core.Reference.BankLifetime
namespace Birth

variable {p : Checked} {q : CheckedProc} {pc i : Nat}

/-- Positions at which an instruction can introduce a direct owner
    with no predecessor in the same slot. -/
def targets (p : Checked) (q : CheckedProc) : Op → List Nat
  | .alloc i _ | .fromWords i _ => [i]
  | op => ((destinations op).getD []).filter (!nonOwning p q ·)

private def inputs (p : Checked) (q : CheckedProc) : Instr → List Nat
  | .step op .. => targets p q op
  | _ => []

/-- A pending slot has an owner introduction in the suffix of this
    procedure. The edge check below validates that approximation. -/
def pending (p : Checked) (q : CheckedProc) (pc : Nat) :=
  (q.code.toList.drop pc).flatMap (inputs p q)

theorem pending_target (site : q.code[pc]? = some (.step op y n)) (hit : i ∈ targets p q op) :
    i ∈ pending p q pc := by
  apply List.mem_flatMap.mpr
  refine ⟨.step op y n,?_,hit⟩
  apply List.mem_of_getElem? (i := 0)
  simpa using site

def Edge (a b born : List Nat) : Prop := ∀ i ∈ b, i ∈ a ∧ i ∉ born
instance (a b born) : Decidable (Edge a b born) := by unfold Edge; infer_instance

def Away (ids reserved : List Nat) := ∀ i ∈ ids, i ∉ reserved
instance (ids rs) : Decidable (Away ids rs) := by unfold Away; infer_instance

def Transfer (p : Checked) (q : CheckedProc) (ids : List Nat) :=
  ids.Nodup ∨ ids.all (nonOwning p q) = true
instance (p q ids) : Decidable (Transfer p q ids) := by unfold Transfer; infer_instance

def Fits (p : Checked) (q : CheckedProc) (name : String) (ids : List Nat) :=
  (∀ i ∈ ids, i < q.decl.slots.length) ∧
    (p.findProc? name).map (fun callee => callee.decl.args.length) = some ids.length
instance (p q name ids) : Decidable (Fits p q name ids) := by unfold Fits; infer_instance

theorem Fits.arity (h : Fits p q name ids) (selected : Machine.findProc p name = .ok callee) :
    ids.length = callee.decl.args.length := by
  have width := h.2
  rw [Interleaving.Hosted.found selected] at width
  exact Option.some.inj width.symm

def Worker (p : Checked) (q : CheckedProc) (pc : Nat) (site : Parallel.Site) :=
  Away (site.left.slots ++ site.right.slots) (pending p q pc) ∧
  ∀ left right : Bool, Edge (pending p q pc) (pending p q (site.continuation left right)) []
instance (p q pc site) : Decidable (Worker p q pc site) := by unfold Worker; infer_instance

def permitted (p : Checked) (q : CheckedProc) (pc : Nat) : Op → Bool
  | .alloc .. | .fromWords .. => true
  | .bank op => bank q.decl q.decl.slots.length op
  | .reserve .. | .protocol .. | .choice => true
  | .move i j => i < q.decl.slots.length && j < q.decl.slots.length && decide (Away [i,j] (pending p q pc))
  | .drop i => !(pending p q pc).contains i
  | .joinStart => (Parallel.site q pc).toOption.any (fun site => decide (Worker p q pc site))
  | .call name _ ids _ => decide (Fits p q name ids ∧ Transfer p q ids ∧ Away ids (pending p q pc))
  | op => ordinary op || (destinations op).isSome

def form (p : Checked) (q : CheckedProc) (pc : Nat) : Instr → Bool
  | .step op y n =>
    let valid := fun next => Edge (pending p q pc) (pending p q next) (targets p q op)
    permitted p q pc op && decide (valid y ∧ valid n)
  | .jump y => decide (Edge (pending p q pc) (pending p q y) [])
  | _ => true

def Body (p : Checked) (q : CheckedProc) :=
  q.decl.nativeLeaf.isNone ∧ (∀ i ∈ pending p q 0, q.decl.args.length ≤ i) ∧ q.code.size > 0 ∧
    ∀ pc : Fin q.code.size, Interleaving.Schedule.bounds q.code.size q.code[pc.val] ∧ form p q pc.val q.code[pc.val]
instance (p q) : Decidable (Body p q) := by unfold Body; infer_instance

/-- Each introduction consumes the sole opportunity to expose an
    allocation in a fresh local position. Calls may forward that position
    after its introduction. -/
def Covers (p : Checked) := ∀ q ∈ p.procs, Body p q
instance (p) : Decidable (Covers p) := by unfold Covers; infer_instance

theorem Covers.body (ok : Covers p) (found : p.findProc? name = some q) : Body p q :=
  ok q (List.mem_of_find?_eq_some (Checked.findProc?_eq p name ▸ found))

theorem Body.action (ok : Body p q) (site : q.code[pc]? = some ins) : form p q pc ins := by
  obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp site
  exact (ok.2.2.2 ⟨pc,inside⟩).2

theorem Body.edges (ok : Body p q) (site : q.code[pc]? = some (.step op y n)) (tag : Bool) :
    Edge (pending p q pc) (pending p q (if tag then y else n)) (targets p q op) := by
  have value := ok.action site
  simp only [form,Bool.and_eq_true,decide_eq_true_eq] at value
  cases tag <;> first | exact value.2.1 | exact value.2.2

theorem Body.operation (ok : Body p q) (site : q.code[pc]? = some (.step op y n)) : permitted p q pc op :=
  (Bool.and_eq_true_iff.mp (ok.action site)).1

theorem Body.bounds (ok : Body p q) (site : q.code[pc]? = some ins) : Interleaving.Schedule.bounds q.code.size ins := by
  obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp site
  exact (ok.2.2.2 ⟨pc,inside⟩).1

theorem Body.within (ok : Body p q) (site : q.code[pc]? = some (.step op y n)) : Linked.Edges q y n := by
  simpa [Linked.Edges,Interleaving.Schedule.bounds] using ok.bounds site

theorem Body.call (ok : Body p q) (site : q.code[pc]? = some (.step (.call name ts ids ws) y n)) :
    Fits p q name ids ∧ Transfer p q ids ∧ Away ids (pending p q pc) :=
  of_decide_eq_true (ok.operation site)

theorem Body.workers (ok : Body p q) (site : q.code[pc]? = some (.step .joinStart y n))
    (found : Parallel.site q pc = .ok fork) :
    Worker p q pc fork ∧ Fits p q fork.left.name fork.left.slots ∧ Fits p q fork.right.name fork.right.slots ∧
      ∀ l r, fork.continuation l r < q.code.size := by
  have chosen := ok.operation site
  simp only [permitted,found,Except.toOption,Option.any_some,decide_eq_true_eq] at chosen
  obtain ⟨_,_,⟨_,l⟩,⟨_,a,b⟩⟩ := ParallelReturn.site_calls _ _ _ found
  refine ⟨chosen,(ok.call l).1,(ok.call a).1,?_⟩
  intro lt rt
  cases lt
  · exact (ok.within b).within rt
  · exact (ok.within a).within rt

end Birth

end Vive.Core.Reference.BankLifetime
