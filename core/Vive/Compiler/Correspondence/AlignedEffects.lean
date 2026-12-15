-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Alignment
import Vive.Compiler.Correspondence.ProviderEffects

/-! Transport a caller's observations between aligned programs.
    The two invocations at each call act on the same intermediate
    memory and host state and deliver the same restored reply slots. -/
namespace Vive.Compiler.Correspondence.Frame.Order
open Core Reference

abbrev Together (p q : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) :=
  Series (fun e m h mem host => EffectOf p policy oracle e m h mem host ∧ EffectOf q policy oracle e m h mem host)

variable {p q : Checked} {policy : RunPolicy} {oracle : Provider.Oracle σ} {a b : CheckedProc} {before mem : Memory}

theorem Together.left (h : Together p q policy oracle events before state mem host) :
    Effects p policy oracle events before state mem host := h.map fun _ _ _ _ _ x => x.1

theorem Together.right (h : Together p q policy oracle events before state mem host) :
    Effects q policy oracle events before state mem host := h.map fun _ _ _ _ _ x => x.2

private theorem invoke (c : Alignment.Certificate p q root) (member : name ∈ c.names)
    (found : Machine.findProc p name = .ok worker)
    (run : Provider.Invocation p policy oracle worker args before h (.returned ok slots) mem host) :
    ∃ other, Machine.findProc q name = .ok other ∧
      Provider.Invocation q policy oracle other args before h (.returned ok slots) mem host := by
  obtain ⟨a,b,left,right,pair⟩ := c.lookup name member
  simp only [Machine.findProc,left,Except.ok.injEq] at found
  subst worker
  refine ⟨b,by simp only [Machine.findProc,right],?_⟩
  simp only [Provider.Invocation,←pair.header.2.1] at run ⊢
  cases native : a.decl.nativeLeaf with
  | some => simpa only [native] using run
  | none =>
    rw [native] at run
    let callee : Alignment.Certificate p q name := ⟨c.names,member,c.lookup⟩
    obtain ⟨_,other,eq⟩ := callee.run left right native run
    cases ‹Machine.Stop› <;> cases eq
    exact other

private theorem Performs.matching {pc : Nat} (cert : Alignment.Certificate p q root) (pair : Alignment.Body p q cert.names a b)
    (site : a.code[pc]? = some (.step op y n)) (one : Performs p a.decl policy slots op event ok out)
    (effect : EffectOf p policy oracle event before h mem host) :
    Performs q b.decl policy slots op event ok out ∧ EffectOf q policy oracle event before h mem host := by
  cases one with
  | primitive raw => cases effect; exact ⟨.primitive raw,.primitive⟩
  | scheduled | denied => cases effect
  | declined refuse => cases effect; exact ⟨.declined refuse,.declined refuse⟩
  | returned =>
    cases effect with
    | returned prep found ran =>
      obtain ⟨_,target,executed⟩ := invoke cert (pair.calls site) found ran
      exact ⟨.returned (Reply.invoked prep target executed),.returned prep target executed⟩

private theorem mutualRefusal (left : Alignment.refusal p p op) (right : Alignment.refusal q q op) :
    Alignment.refusal p q op := by
  cases op <;> try exact left
  rename_i name types ids ws
  cases ws <;> try rfl
  cases a : p.findProc? name <;> cases b : q.findProc? name <;>
    simp only [Alignment.refusal,a,b,Option.all,Bool.or_true,←Bool.or_assoc,Bool.or_self,Bool.and_self,
      Bool.or_eq_true,Bool.and_eq_true] at left right ⊢
  rcases left with hl|hl <;> rcases right with hr|hr <;> simp [hl,hr]

private theorem Actual.skip (run : Actual p q₀ policy start pc slots events) (n : Nat) :
    Actual p q₀ policy start (Alignment.skip q₀ n pc) slots events := by
  induction n generalizing pc with
  | zero => exact run
  | succ n ih =>
    rw [Alignment.skip]
    split
    · exact ih (.jump run (by assumption))
    · exact run

theorem Actual.transport (cert : Alignment.Certificate p q root) (pair : Alignment.Body p q cert.names a b)
    (local_ : a.decl.nativeLeaf = none) (ran : Actual p a policy start pc slots events)
    (effects : Effects p policy oracle events before h mem host) :
    ∃ j, Alignment.Site p q cert.names a b pc j ∧ Actual q b policy start j slots events ∧
      Together p q policy oracle events before h mem host := by
  induction ran generalizing mem host with
  | start => cases effects; exact ⟨0,pair.enter local_,.start,.nil⟩
  | jump _ at_ ih =>
    obtain ⟨_,site,past,chain⟩ := ih effects
    exact ⟨_,site.jump at_,past,chain⟩
  | @act pc slots past op y n e ok t _ at_ act ih =>
    obtain ⟨_,_,prior,one⟩ := effects.last
    obtain ⟨_,site,path,chain⟩ := ih prior
    obtain ⟨l,r,found,yes,no⟩ := site.step at_
    obtain ⟨step,result⟩ := act.matching cert pair at_ one
    refine ⟨if ok then l else r,?_,.act (path.skip _) found step,chain.append (.cons ⟨one,result⟩ .nil)⟩
    cases ok
    · exact no (mutualRefusal (act.enabled rfl) (step.enabled rfl))
    · exact yes
  | localTransfer _ fail => contradiction

def Returns (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (name : String) (args : Slots)
    (before : Memory) (h : σ) (events : List Event) (ok : Bool) (slots : Slots) (mem : Memory) (host : σ) :=
  ∃ a pc, p.findProc? name = some a ∧ a.decl.nativeLeaf = none ∧ a.code[pc]? = some (.ret ok) ∧
    Actual p a policy (entrySlots a args) pc slots events ∧ Effects p policy oracle events before h mem host

theorem returns_iff (hit : p.findProc? name = some a) (local_ : a.decl.nativeLeaf = none) :
    (∃ events, Returns p policy oracle name args before h events ok slots mem host) ↔
      Provider.Execution p policy oracle (Machine.frame a args) [] before h (.returned ok slots) mem host := by
  constructor
  · rintro ⟨_,_,_,at_,_,site,seen,effects⟩
    cases Option.some.inj (at_.symm.trans hit)
    exact seen.result effects site
  · intro run
    obtain ⟨pc,events,site,seen,effects⟩ := execution_iff.mp run
    exact ⟨events,a,pc,hit,local_,site,seen,effects⟩

theorem Returns.transport (cert : Alignment.Certificate p q name)
    (run : Returns p policy oracle name args before h events ok slots mem host) :
    Returns q policy oracle name args before h events ok slots mem host ∧
      Together p q policy oracle events before h mem host := by
  obtain ⟨a,b,left,right,pair⟩ := cert.lookup name cert.rootMem
  obtain ⟨_,_,found,local_,ret,actual,used⟩ := run
  cases Option.some.inj (found.symm.trans left)
  obtain ⟨_,site,ran,both⟩ := actual.transport cert pair local_ used
  have target := ran.skip b.code.size
  rw [Link.entrySlots_eq pair.header.1 args] at target
  exact ⟨⟨b,_,right,pair.header.2.1.symm.trans local_,site.exit ret (.inr ⟨_,rfl⟩),target,both.right⟩,both⟩

end Vive.Compiler.Correspondence.Frame.Order
