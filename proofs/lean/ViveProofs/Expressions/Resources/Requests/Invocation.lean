-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Resources.Requests.Steps

/-! At a call, the desired native request is either the current
    request, inside its callee, or later in its caller. A retained
    callee contributes a lexical descent. A framed callee supplies
    its own native prefix from the prepared arguments. -/
namespace ViveProofs.Expressions.Resources
open Vive.Core Vive.Compiler.Correspondence

namespace Requests
open Reference Lexical.Owned.Exact
open Lexical.SmallStep (raisedAt)
open Lexical.SmallStep.Requested (Watcher native Pending)
open ViveProofs.Divergence (Configuration Continues Segment)

open Interactions (Body)
open ViveProofs.Ownership.Divergence (config saved)
variable {p : Body} {ctx : Session g σ} {w : Watcher σ} {a : Paths.Location σ}

def Reached (p : Body) (ctx : Session g σ) (w : Watcher σ) (k : Nat) (a : Paths.Location σ) :=
  Paths.Outside p (MayAsk g ctx.policy ctx.oracle w) (a.expose p) ∨ Later p ctx w k a

private theorem foreign (family : Family p g) (query : (a.expose p).next p (.request (.procedure name) xs))
    (fetch : a.proc.code[a.pc]? = some (.step (.call name ty args ws) y z))
    (prep : prepareCall a.slots args ws = .ok (some (xs,parents)))
    (found : Machine.findProc g name = .ok target) (leaf : target.decl.nativeLeaf = some fn)
    (h : Until g ctx.policy ctx.oracle w k (config a [])) : Reached p ctx w k a := by
  cases h with
  | here hit =>
    have none : p.definition name = none := by
      cases own : p.definition name
      · rfl
      · obtain ⟨member⟩ := family.local_ found (by simp [own])
        have := member.internal
        simp [leaf] at this
    obtain ⟨_,key,ok,native_,pending_⟩ :=
      (Lexical.SmallStep.raised_here (f := a.frame) (w := (a.mem,a.host)) fetch prep).mp hit
    exact .inl ⟨name,xs,query,none,.native ok native_ pending_⟩
  | @step _ b n move rest =>
    obtain ⟨f,ks,m,host⟩ := b
    change Provider.Step g ctx.policy ctx.oracle ⟨a.proc,a.pc,a.slots⟩ [] a.mem a.host (.next f ks m) host at move
    cases move with
    | ordinary raw => simp [Machine.advance,fetch,prep,found,leaf,bind,Except.bind,throw] at raw
    | foreign c =>
      cases c with
      | dispatch site got lookup declared reply =>
        exact .inr ⟨_,_,.reply site got (.native lookup declared reply),rfl,n,Nat.lt_succ_self _,rest⟩

theorem call (family : Family p g) (query : (a.expose p).next p (.request (.procedure name) xs))
    (fetch : a.proc.code[a.pc]? = some (.step (.call name ty args ws) y z))
    (prep : prepareCall a.slots args ws = .ok (some (xs,parents))) (found : Machine.findProc g name = .ok target)
    (h : Until g ctx.policy ctx.oracle w k (config a [])) : Reached p ctx w k a := by
  cases leaf : target.decl.nativeLeaf with
  | some fn => exact foreign family query fetch prep found leaf h
  | none =>
    have local_ : target.decl.nativeLeaf.isSome = false := by simp [leaf]
    let call_ := saved a args parents y z
    let child : Configuration σ := ⟨Machine.frame target xs,[],a.mem,a.host⟩
    obtain ⟨fuel,lt,inside⟩ := h.advance (Marked.stepCall fetch prep found local_)
    change Until _ _ _ _ _ (child.under call_ []) at inside
    rcases inside.separate with own | ⟨bit,out,m,last,r,ret,smaller,later⟩
    · cases member_ : p.definition name with
      | none => exact .inl ⟨name,xs,query,member_,.worker found leaf (pending_iff.mpr ⟨fuel,own⟩)⟩
      | some _ => exact .inr ⟨_,_,.enter fetch prep found local_,by simp [Paths.Event.visible,member_],fuel,lt,own⟩
    · have ran : Provider.Execution g ctx.policy ctx.oracle (Machine.frame target xs) [] a.mem a.host (.returned bit out) m last := ret
      obtain ⟨_,seen⟩ := Marked.History.ofExecution ran
      obtain ⟨_,details⟩ := recorded seen
      exact .inr ⟨_,_,.reply fetch prep (.worker found local_ ⟨_,_,details⟩),rfl,r,Nat.lt_trans smaller lt,later⟩

end Requests

end ViveProofs.Expressions.Resources
