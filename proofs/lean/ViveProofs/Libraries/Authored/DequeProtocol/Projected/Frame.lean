-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.DequeProtocol.Projected.Binding

/-! The last five slots alternate between a scan and its pending probe.
    Refusal drops the pending role without changing Reference memory. -/
namespace ViveProofs.Libraries.Authored.DequeProtocol.Projected
open Vive.Core Reference Library Collection IndexedSort
open scoped WordDeque.Transfer.Loop

def fields (r : Ring.Request) (needle : Value) (o : Outcome) : Slots :=
  #[some (root r),some o.state.policy,ref needle,o.answer.map (fun a => Ring.val a.1),
    o.answer.map (fun a => Ring.val (flag a.2))]

def reaches (p : Checked) (q : CheckedProc) (r : Ring.Request) (needle : Value)
    (pc : Nat) (slots : Slots) (m : Memory) (o : Outcome) :=
  ∃ n, Returns p r.policy n ⟨q,pc,slots⟩ m o.answer.isSome (fields r needle o) o.state.mem

variable {p : Checked} {q : CheckedProc}
variable (g : Kernel rs p q ty) (s : Search) (needle : Value) (x : State)
local notation "passes" => reaches p q s.toRequest needle

def loop (order : Option UInt64 := none) :=
  fields s.toRequest needle ⟨x,none⟩ ++ #[none,order.map Value.word,some s.scan.token,none,none]
def pending (key : Option Value) (order : Option UInt64) (loan : Bool) :=
  fields s.toRequest needle ⟨x,none⟩ ++
    #[key,order.map Value.word,none,some s.scan.pending,if loan then ref (s.ring.at_ s.scan.logical) else none]

include g in
theorem refuse (order : Option UInt64) :
    passes 3 (pending s needle x none order false) x.mem ⟨x,none⟩ := by
  let f := pending s needle x none order false
  have neutral : Reference.release s.scan.pending x.mem = x.mem := by
    simp [Scan.pending,role,Ring.val,Reference.release]
  have drop : runOp s.policy f x.mem (.drop 8)=.ok ⟨true,f.set! 8 none,x.mem⟩ := by
    change Except.ok (Effect.mk true _ (Reference.release s.scan.pending x.mem))=_
    rw [neutral]
  exact ⟨2,_,(step (g.body.site 3) drop).trans (ret (g.body.site 4)),rfl⟩

theorem unlend (key order) :
    runOp s.policy (pending s needle x key order true) x.mem (.drop 9) =
      .ok ⟨true,pending s needle x key order false,x.mem⟩ := by
  change Except.ok (Effect.mk true _ (Reference.release (.reference _) _)) = _
  rw [Reference.release]; rfl

theorem retire (d : Disposal p) (site : q.code[7]? = some d.instr) (t : State) (key : Value) (order : UInt64)
    (h : d.settled s.policy key x t ok)
    (rest : passes (if ok then 8 else 3) (pending s needle t none order false) t.mem out) :
    passes 7 (pending s needle x key order false) x.mem out := by
  let src := pending s needle x key order false
  obtain ⟨_,next⟩ := rest
  cases d with
  | drop =>
    obtain ⟨rfl,rfl⟩ := h
    let m := Reference.release key x.mem
    have drop : runOp s.policy src x.mem (.drop 5) =
        .ok ⟨true,pending s needle ⟨x.policy,m⟩ none order false,m⟩ := rfl
    exact ⟨_,next.before (step (no:=8) site drop)⟩
  | call w fallible =>
    obtain ⟨bad,_,sub⟩ := h
    have pc : (if ok then 8 else if fallible then 3 else 8) = (if ok then 8 else 3) := by
      cases ok
      · simp [bad rfl]
      · rfl
    rw [←pc] at next
    exact ⟨_,w.call (s:=src) site rfl sub (Nat.le_refl _) (by restoreDeque) next⟩

include g in
theorem resume (a : s.scan.active) (k : Key g.key needle)
    (rest : passes 1 (loop (s.advance a k.order.toNat) needle x) x.mem out) :
    passes 8 (pending s needle x none k.order false) x.mem out := by
  let reply : Reply := ⟨{s with mem:=x.mem},a,k.order⟩
  have sub := g.answer.cert.executes reply
  rw [Reply.respond,if_pos (show reply.order false ≤ 2 from k.bound)] at sub
  let src := pending s needle x none k.order false
  let dst (o : Option UInt64) := loop (s.advance a k.order.toNat) needle x o
  have drop : runOp s.policy (dst k.order) x.mem (.drop 6) = .ok ⟨true,dst none,x.mem⟩ := by
    change Except.ok (Effect.mk true _ (Reference.release (.word _) _)) = _
    rw [Reference.release]; rfl
  obtain ⟨_,next⟩ := rest
  have back := next.before ((step (g.body.site 9) drop).trans (Library.jump (g.body.site 10)))
  exact ⟨_,g.answer.call (s:=src) (g.body.site 8) rfl sub (Nat.le_refl _) (by restoreDeque) back⟩

include g in
theorem finish (h : ¬s.scan.active) :
    passes 11 (loop s needle x) x.mem ⟨x,s.answer⟩ := by
  have sub := g.result.cert.executes {s with mem:=x.mem}
  rw [Search.result,if_neg h] at sub
  let out := fields s.toRequest needle ⟨x,s.answer⟩
  let done := out ++ Array.replicate 5 none
  have stop : Returns p s.policy 1 ⟨q,15,done⟩ x.mem true out x.mem :=
    ⟨done,ret (g.body.site 15),rfl⟩
  have fetched := g.result.call (s:=loop s needle x) (g.body.site 14)
    rfl sub (Nat.le_refl _) (by restoreDeque) stop
  exact ⟨_,fetched.before (Library.jump (g.body.site 11))⟩

end ViveProofs.Libraries.Authored.DequeProtocol.Projected
