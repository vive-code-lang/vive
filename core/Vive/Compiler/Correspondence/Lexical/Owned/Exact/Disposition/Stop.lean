-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Disposition.Order

/-!
# Cutting a worker at the selected pending call

To read the values of a suspended frame, turn a selected call
into a successful return for the local validator. A backwards
reachability certificate ensures that a prefix leading to this
request passes only through instructions left intact by the
cut. The callee graph and all earlier replies are the originals.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Disposition

open Core Reference Marked
open Paths (Focus Location Event Active)
open Interruption (Pending Origin Stack)
variable {g : Checked} {ctx : Session g σ} {p : Program}


abbrev Select := Nat → Instr → Bool

def edges : Instr → List Nat
  | .jump i => [i]
  | .step _ a b => [a,b]
  | _ => []

def stop (selected : Select) (pc : Nat) (site : Instr) : Instr :=
  if selected pc site then .ret true else match site with
  | .ret _ => .ret false
  | _ => site

private def included (pcs : Array Bool) (i : Nat) := pcs[i]?.getD false

def reachable (selected : Select) (code : Array Instr) : Array Bool := Id.run do
  let mut pcs := code.mapIdx selected
  for _ in [:code.size] do
    let prev := pcs
    for i in [:code.size] do
      let pc := code.size-i-1
      if (edges code[pc]!).any (included pcs) then pcs := pcs.set! pc true
    if pcs == prev then break
  return pcs

def Closed (selected : Select) (q : CheckedProc) (pcs : Array Bool) :=
  ∀ pair ∈ q.code.toList.zipIdx,
    (selected pair.2 pair.1 → included pcs pair.2) ∧
    (∀ i ∈ edges pair.1, included pcs i → included pcs pair.2 ∧ stop selected pair.2 pair.1 = pair.1)

instance {selected : Select} : Decidable (Closed selected q pcs) := by unfold Closed; infer_instance

structure Cut (selected : Select) (q : CheckedProc) where
  worker : CheckedProc
  decl : worker.decl = q.decl
  code : worker.code = q.code.mapIdx (stop selected)
  sites : Array Bool
  valid : Closed selected q sites

def cut (selected : Select) (q : CheckedProc) : Result (Cut selected q) :=
  let sites := reachable selected q.code
  if valid : Closed selected q sites then
    let code := q.code.mapIdx (stop selected)
    let worker := q.withCode code
    if eq : worker.code = code then .ok ⟨worker,rfl,eq,sites,valid⟩ else .error "cut changed the frame instructions"
  else .error "a preceding selected call can reach another selected call"

namespace Cut

variable {policy : RunPolicy} {oracle : Provider.Oracle σ} {q : CheckedProc} {pc : Nat} {selected : Select} (c : Cut selected q)

theorem target (fetch : q.code[pc]? = some ins) (here : selected pc ins) :
    included c.sites pc ∧ c.worker.code[pc]? = some (.ret true) := by
  have memo := c.valid (ins,pc) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using fetch))
  exact ⟨memo.1 here,by simp [c.code,fetch,stop,here]⟩

private theorem prior (fetch : q.code[pc]? = some ins) (jump : dst ∈ edges ins) (used : included c.sites dst) :
    included c.sites pc ∧ c.worker.code[pc]? = some ins := by
  have memo := c.valid (ins,pc) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using fetch))
  obtain ⟨yes,eq⟩ := memo.2 _ jump used
  exact ⟨yes,by simp [c.code,fetch,eq]⟩

private theorem visible (op : Op) : effects c.worker op s result = effects q op s result := by
  have same : releaseAt c.worker op = releaseAt q op := by cases op <;> simp [releaseAt,c.decl]
  simp [effects,releases,same]

private theorem take {b : Bool} {y z : Nat} : (if b then y else z) ∈ edges (.step op y z) := by cases b <;> simp [edges]

theorem replay (seg : Segment g policy oracle q xs m h pc slots n k trace) (reach : included c.sites pc) :
    Segment g policy oracle c.worker xs m h pc slots n k trace := by
  induction seg with
  | start =>
    have eq : entrySlots q xs = entrySlots c.worker xs := by simp [entrySlots,c.decl]
    rw [eq]; exact .start
  | jump _ site next =>
    obtain ⟨ok,hit⟩ := c.prior site (by simp [edges]) reach
    exact .jump (next ok) hit
  | denied _ site no next =>
    obtain ⟨ok,hit⟩ := c.prior site (by simp [edges]) reach
    exact .denied (next ok) hit no
  | op _ site ran next =>
    obtain ⟨ok,hit⟩ := c.prior site take reach
    simpa [c.visible] using (next ok).op hit ran
  | call _ site prep found local_ child next =>
    obtain ⟨ok,hit⟩ := c.prior site take reach
    exact .call (next ok) hit prep found local_ child
  | native _ site prep found leaf reply next =>
    obtain ⟨ok,hit⟩ := c.prior site take reach
    exact .native (next ok) hit prep found leaf reply

theorem inspect (seg : Segment g policy oracle q xs m h pc slots n k trace) (fetch : q.code[pc]? = some ins)
    (here : selected pc ins) : Marked.History g policy oracle c.worker 0 (entrySlots q xs) m h trace true slots n k := by
  obtain ⟨ok,hit⟩ := c.target fetch here
  simpa [entrySlots,c.decl] using (c.replay seg ok).returned hit

end Cut

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Disposition
