-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Origin
import Vive.Compiler.Correspondence.Lexical.SmallStep.Intent
import Vive.Compiler.Correspondence.Lexical.Borrowed.Execution

/-! A source call enters its selected helper with the corresponding
    arguments. Both call sites can therefore witness exactly the
    same pending native requests within one fewer authored descent. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace SmallStep
namespace Requested
open Core Core.Reference
open Region.Reference (World Local activation actual)
def intercept (arbiter : Option String) (watch : Watcher σ) : Interest (World σ)
  | .foreign f,args,w => watch (.external f.symbol) (HostFrame.initial f.formals args) w
  | .launch ..,_,w => ∃ key ∈ arbiter, watch (.external key) #[] w
  | _,_,_ => False

def declared (b : Borrowed.Family en arbiter) := b.members.map b.symbol

def active (b : Borrowed.Family en arbiter) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (notice : Watcher σ) (depth : Nat) (site : Activation) : Probe σ :=
  ⟨Intent.mark (b.model oracle) (intercept arbiter notice) depth site,raised b.graph policy oracle (declared b) notice depth,disabled b.graph policy⟩

def Corresponding (b : Borrowed.Family en arbiter) (policy : RunPolicy) (oracle : Provider.Oracle σ) (watch : Watcher σ) (depth : Nat) :=
  ∀ {key plan} (m : Borrowed.Member b key plan) {xs words roots}, m.profile.accepts xs → m.defn.decl.params.read xs = some (words,roots) →
  ∀ w, Intent.finds (b.model oracle) (intercept arbiter watch) depth key xs w ↔
    Finds b.graph policy oracle (declared b) watch depth (.next (m.frame xs) [] w.1,w.2)

variable {b : Borrowed.Family enabled arbiter} {policy : RunPolicy} {oracle : Provider.Oracle σ} {watch : Watcher σ}

theorem price_one (m : Borrowed.Member b key plan) : price (declared b) m.proc = 1 := by
  unfold price
  have hit : m.proc.decl.name ∈ declared b := by
    rw [Routes.memberName m.selected]
    exact List.mem_map.mpr ⟨_,m.listed,rfl⟩
  rw [if_pos hit]

theorem monitor (closed : b.Closed) (service : b.admits oracle)
    (prior : ∀ i, i < n → Corresponding b policy oracle watch i) (u : Activation) :
    Listening (b.imports u.local_) b.graph policy oracle (actual b.graph policy oracle) u.roots (active b policy oracle watch n u) where
  clear := fun _ _ => id
  call := by
    intro req sig args xs ys world picked given eq fits
    obtain ⟨name,loans,k,rfl,src,m,lends,rfl⟩ := closed.imported picked
    obtain ⟨vals,roots,h⟩ := Borrowed.Formals.provided given
    obtain ⟨_,prepared,_⟩ := eq.formals h
    change Intent.mark (b.model oracle) _ n u (.procedure name loans) args world ↔
      raised b.graph policy oracle _ watch n (b.symbol k) _ world
    rw [raised_worker m.selected m.internal,price_one m]
    cases n with
    | zero => simp [Intent.mark,layer,intercept]
    | succ j =>
      have source : (b.model oracle) k = some m.defn := m.body
      have accept : u.local_.decl.params.lends m.defn.decl.params loans := lends
      have read : m.defn.decl.params.supply u.roots loans args = some xs := given
      rw [Intent.entered (env := u) src source accept read]
      simp only [intercept,false_or,Nat.add_sub_cancel,Nat.succ_le_succ_iff,Nat.zero_le,true_and]
      exact (Intent.congruent eq).trans (prior j (by omega) m fits prepared world)
  native := by
    intro key f args w hit
    change Intent.mark (b.model oracle) _ n u (.foreign f) args w ↔ raised b.graph policy oracle _ watch n key _ w
    rw [Intent.direct (by trivial)]
    cases enabled
    · cases hit
    · obtain ⟨q,chosen,info⟩ := HostFrame.selected (HostFrame.public_service hit).1
      exact (raised_foreign chosen (HostFrame.leaf info)).symm
  launch := by
    intro g name w
    change Intent.mark (b.model oracle) _ n u (.launch g name) [] w ↔ ∃ key ∈ arbiter, raised b.graph policy oracle _ watch n key #[] w
    rw [Intent.direct (by trivial)]
    change (∃ key ∈ arbiter, watch (.external key) #[] w) ↔ _
    apply exists_congr
    intro key
    constructor
    · rintro ⟨present,v⟩
      obtain ⟨q,hit,leaf⟩ := Launch.supplies.offers service present
      exact ⟨present,(raised_foreign hit leaf).mpr v⟩
    · rintro ⟨present,v⟩
      obtain ⟨q,hit,leaf⟩ := Launch.supplies.offers service present
      exact ⟨present,(raised_foreign hit leaf).mp v⟩
  access := by
    intro name kind args w
    change ¬Intent.mark (b.model oracle) _ n u (.access name kind) args w
    rw [Intent.direct (by trivial)]
    exact id
  routes := by
    intro name q hit args w
    obtain ⟨found,fresh,inner⟩ := Routes.selected hit
    exact Finds.transparent found inner fresh

end Requested

end SmallStep

end Vive.Compiler.Correspondence.Lexical
