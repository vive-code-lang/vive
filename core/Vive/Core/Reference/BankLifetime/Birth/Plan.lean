-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Typed
import Vive.Core.IR.ControlFlow

namespace Vive.Core.Reference.BankLifetime
namespace Birth

variable {p : Checked} {q : CheckedProc} {pc i : Nat}

private def directTargets : Op → List Nat
  | .alloc i _ | .fromWords i _ => [i]
  | op => (destinations op).getD []

private def mayIssue (i : Nat) : Instr → Bool
  | .step (.call _ _ ids _) .. => ids.contains i
  | .step op .. => (directTargets op).contains i
  | _ => false

/-- The caller can reserve a vacant owner parameter for the callee's
    first introduction. Each supplied live owner already has a name. -/
def vacancies (q : CheckedProc) := (List.range q.decl.args.length).filter fun i =>
  q.decl.args[i]?.any (fun a => !a.live && a.ty == Ty.owner) && q.code.any (mayIssue i)

def requested (p : Checked) (name : String) := ((p.findProc? name).map vacancies).getD []

theorem requested_eq (at_ : Machine.findProc p name = .ok q) : requested p name = vacancies q := by
  unfold requested
  rw [Interleaving.Hosted.found at_]; rfl

def positionsOf (ids req : List Nat) := req.filterMap (ids[·]?)

/-- Positions at which an instruction can introduce a direct owner
    with no predecessor in the same slot. -/
def targets (p : Checked) (q : CheckedProc) : Op → List Nat
  | .alloc i _ | .fromWords i _ => [i]
  | .call name _ ids _ => positionsOf ids (requested p name)
  | op => ((destinations op).getD []).filter (!nonOwning p q ·)

private def positionsAt (p : Checked) (q : CheckedProc) : Instr → List Nat
  | .step op .. => targets p q op
  | _ => []

/-- A pending slot may receive its first direct owner from a reachable
    instruction. Body checks validate the proposed positions on every
    edge, including the continuations of every worker combination. -/
def forecast (p : Checked) (q : CheckedProc) : Array (List Nat) :=
  let here := q.code.map (fun ins => (positionsAt p q ins).foldl (fun mask i => mask ||| (1 <<< i)) 0)
  let masks := backwardBits q.code fun pc after =>
    q.code[pc]!.successors.foldl (fun acc i => acc ||| after[i]!) here[pc]!
  let slots := List.range q.decl.slots.length
  masks.map (fun mask => if mask == 0 then [] else slots.filter mask.testBit)

def pending (p : Checked) (q : CheckedProc) (pc : Nat) := (forecast p q)[pc]!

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

def Grants (ids req wait : List Nat) :=
  ∀ i ∈ positionsOf ids req, i ∈ wait ∧ ids.Nodup
instance (ids req wait) : Decidable (Grants ids req wait) := by unfold Grants; infer_instance

theorem Grants.at (h : Grants ids req wait) (member : j ∈ req) (actual : ids[j]? = some i) :
    i ∈ wait ∧ ids.Nodup :=
  h i (List.mem_filterMap.mpr ⟨j,member,actual⟩)

def Fork (p : Checked) (rs : Array (List Nat)) (pc : Nat) (site : Parallel.Site) :=
  Grants site.left.slots (requested p site.left.name) rs[pc]! ∧
  Grants site.right.slots (requested p site.right.name) rs[pc]! ∧
  ∀ left right : Bool, Edge rs[pc]! rs[site.continuation left right]! (site.left.slots ++ site.right.slots)
instance (p rs pc site) : Decidable (Fork p rs pc site) := by unfold Fork; infer_instance

abbrev Worker (p : Checked) (q : CheckedProc) := Fork p (forecast p q)

def permits (p : Checked) (q : CheckedProc) (rs : Array (List Nat)) (pc : Nat) : Op → Bool
  | .alloc .. | .fromWords .. => true
  | .bank op => bank q.decl q.decl.slots.length op
  | .reserve .. | .protocol .. | .choice => true
  | .move i j => i < q.decl.slots.length && j < q.decl.slots.length && decide (Away [i,j] rs[pc]!)
  | .drop i => !(rs[pc]!).contains i
  | .joinStart => (Parallel.site q pc).toOption.any (fun site => decide (Fork p rs pc site))
  | .call name _ ids _ => decide (Fits p q name ids ∧ Transfer p q ids ∧ Grants ids (requested p name) rs[pc]!)
  | op => ordinary op || (destinations op).isSome

abbrev permitted (p : Checked) (q : CheckedProc) := permits p q (forecast p q)

def passed : Op → List Nat
  | .call _ _ ids _ => ids
  | _ => []

def instruction (p : Checked) (q : CheckedProc) (rs : Array (List Nat)) (pc : Nat) : Instr → Bool
  | .step op y n =>
    let needed := ∀ i ∈ targets p q op, i ∈ rs[pc]!
    let valid := fun k => Edge rs[pc]! rs[k]! (targets p q op) ∧ Away (passed op) rs[k]!
    permits p q rs pc op && decide (needed ∧ valid y ∧ valid n)
  | .jump y => decide (Edge rs[pc]! rs[y]! [])
  | _ => true

abbrev form (p : Checked) (q : CheckedProc) := instruction p q (forecast p q)

def Consistent (p : Checked) (q : CheckedProc) (rs : Array (List Nat)) :=
  q.decl.nativeLeaf.isNone ∧ (∀ i ∈ rs[0]!, i < q.decl.args.length → i ∈ vacancies q) ∧ q.code.size > 0 ∧
    ∀ pc : Fin q.code.size, Interleaving.Schedule.bounds q.code.size q.code[pc.val] ∧ instruction p q rs pc.val q.code[pc.val]
instance (p q rs) : Decidable (Consistent p q rs) := by unfold Consistent; infer_instance

abbrev Body (p : Checked) (q : CheckedProc) := Consistent p q (forecast p q)

/-- An introduction into a local or a vacant formal uses its bank for
    the first time. A caller can transfer this right to one callee. -/
def Covers (p : Checked) := ∀ q ∈ p.procs, Body p q
instance (p) : Decidable (Covers p) := by unfold Covers; infer_instance

theorem Covers.body (ok : Covers p) (found : p.findProc? name = some q) : Body p q :=
  ok q (List.mem_of_find?_eq_some (Checked.findProc?_eq p name ▸ found))

theorem Body.action (ok : Body p q) (site : q.code[pc]? = some ins) : form p q pc ins := by
  obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp site
  exact (ok.2.2.2 ⟨pc,inside⟩).2

theorem Body.pending_target (ok : Body p q) (site : q.code[pc]? = some (.step op y n)) (hit : i ∈ targets p q op) :
    i ∈ pending p q pc := by
  have value := ok.action site
  simp only [form,instruction,Bool.and_eq_true,decide_eq_true_eq] at value
  exact value.2.1 i hit

theorem Body.edge (ok : Body p q) (site : q.code[pc]? = some (.step op y n)) (tag : Bool) :
    Edge (pending p q pc) (pending p q (if tag then y else n)) (targets p q op) ∧
      Away (passed op) (pending p q (if tag then y else n)) := by
  have value := ok.action site
  simp only [form,instruction,Bool.and_eq_true,decide_eq_true_eq] at value
  cases tag <;> first | exact value.2.2.1 | exact value.2.2.2

theorem Body.edges (ok : Body p q) (site : q.code[pc]? = some (.step op y n)) (tag : Bool) :
    Edge (pending p q pc) (pending p q (if tag then y else n)) (targets p q op) :=
  (ok.edge site tag).1

theorem Body.operation (ok : Body p q) (site : q.code[pc]? = some (.step op y n)) : permitted p q pc op :=
  (Bool.and_eq_true_iff.mp (ok.action site)).1

theorem Body.bounds (ok : Body p q) (site : q.code[pc]? = some ins) : Interleaving.Schedule.bounds q.code.size ins := by
  obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp site
  exact (ok.2.2.2 ⟨pc,inside⟩).1

theorem Body.within (ok : Body p q) (site : q.code[pc]? = some (.step op y n)) : Linked.Edges q y n := by
  simpa [Linked.Edges,Interleaving.Schedule.bounds] using ok.bounds site

theorem Body.call (ok : Body p q) (site : q.code[pc]? = some (.step (.call name ts ids ws) y n)) :
    Fits p q name ids ∧ Transfer p q ids ∧ Grants ids (requested p name) (pending p q pc) :=
  of_decide_eq_true (ok.operation site)

theorem Body.workers (ok : Body p q) (site : q.code[pc]? = some (.step .joinStart y n))
    (found : Parallel.site q pc = .ok fork) :
    Worker p q pc fork ∧ Fits p q fork.left.name fork.left.slots ∧ Fits p q fork.right.name fork.right.slots ∧
      ∀ l r, fork.continuation l r < q.code.size := by
  have chosen := ok.operation site
  simp only [permitted,permits,found,Except.toOption,Option.any_some,decide_eq_true_eq] at chosen
  obtain ⟨_,_,⟨_,l⟩,⟨_,a,b⟩⟩ := ParallelReturn.site_calls _ _ _ found
  refine ⟨chosen,(ok.call l).1,(ok.call a).1,?_⟩
  intro lt rt
  cases lt
  · exact (ok.within b).within rt
  · exact (ok.within a).within rt

end Birth

end Vive.Core.Reference.BankLifetime
