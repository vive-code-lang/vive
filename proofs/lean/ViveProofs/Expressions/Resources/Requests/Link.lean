-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Resources.Requests.Physical
import ViveProofs.Diagnostics.Linking.Frames

/-! A prepared native request can be recognized by a single
    transition with a Boolean marker. This observation at the
    current frame is independent of whether the real provider
    has a reply. Linked frames therefore have the same pending
    request with the same actual arguments. -/
namespace ViveProofs.Expressions.Resources
open Vive.Core Vive.Compiler.Correspondence

namespace Requests
open Reference Lexical.Owned.Exact
open Lexical.SmallStep (raisedAt)
open Lexical.SmallStep.Requested (Watcher native Pending)
open ViveProofs.Divergence (Configuration Continues Segment)

def probe (w : Watcher σ) (h : σ) : Provider.Oracle Bool :=
  fun leaf args mem _ _ after_ => w leaf args (mem,h) ∧ after_ = true

theorem marked (x : Configuration σ) (p : RunPolicy) :
    At g w x ↔ ∃ next_, Provider.Step g p (probe w x.host) x.frame x.stack x.memory false next_ true := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,site,prep,_,_,found,leaf,ok⟩
    exact ⟨_,.foreign (.dispatch site prep found leaf (show probe w x.host _ _ _ false ⟨false,#[],x.memory⟩ true from ⟨ok,rfl⟩))⟩
  · rintro ⟨_,go⟩
    cases go with
    | foreign call =>
      cases call with
      | dispatch site prep found leaf ok => exact ⟨_,_,_,_,_,_,_,_,site,prep,_,_,found,leaf,ok.1⟩

private theorem agrees (policy : RunPolicy) (valid : Link.Valid p q rename names mode)
    (cur : Link.Frames rename names f g mode) (save : Link.Saves rename names ks ls mode) :
    At p w ⟨f,ks,m,h⟩ ↔ At q w ⟨g,ls,m,h⟩ := by
  rw [marked _ policy,marked _ policy]
  constructor
  · rintro ⟨_,go⟩
    obtain ⟨_,move,_⟩ := Link.provider_step valid cur save go
    exact ⟨_,move⟩
  · rintro ⟨_,go⟩
    obtain ⟨_,move,_⟩ := Link.provider_back valid cur save go
    exact ⟨_,move⟩

theorem linked (c : Link.Certificate p q rename root mode)
    (first : p.findProc? root = some a) (last : q.findProc? (rename root) = some b) :
    Pending p policy o w a xs m h ↔ Pending q policy o w b xs m h := by
  let start := ViveProofs.Diagnostics.Linking.begin c first last xs
  constructor
  · rintro ⟨_,_,_,_,path,hit⟩
    obtain ⟨_,_,go,pair,saved⟩ := ViveProofs.Diagnostics.Linking.reached c.valid start path
    exact ⟨_,_,_,_,go,(agrees policy c.valid pair saved).mp hit⟩
  · rintro ⟨_,_,_,_,path,hit⟩
    obtain ⟨_,_,go,pair,saved⟩ := ViveProofs.Diagnostics.Linking.reached_back c.valid start path
    exact ⟨_,_,_,_,go,(agrees policy c.valid pair saved).mpr hit⟩

end Requests

end ViveProofs.Expressions.Resources
