-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Source
import Vive.Compiler.Correspondence.Lexical.Borrowed.Validation

/-! A verified lexical member dispatches its pending calls with prepared
    arguments satisfying the callee's entry contract. Nested calls
    therefore stay live, even if they never return. A native operation
    requires the corresponding supplier to answer. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace SmallStep
open Core Reference
open Region.Reference (World)

def Responsive (g : Checked) (oracle : Provider.Oracle σ) :=
  ∀ {n f}, HostFrame.offered g n = some f → ∀ args, args.length = f.formals.length →
    ∀ w, ∃ v z, f.response oracle args w v z

def permission (b : Borrowed.Family enabled arbiter) : Offers Activation :=
  fun site => (b.imports site.local_).Allows site.roots

def answersOf (b : Borrowed.Family enabled arbiter) (oracle : Provider.Oracle σ) : Responses Activation (World σ) :=
  replies (b.model oracle) (b.model oracle).produces

variable {arbiter : Option String} {enabled : Bool} {b : Borrowed.Family enabled arbiter} {oracle : Provider.Oracle σ} {policy : RunPolicy}

private theorem member (ok : b.Closed) (m : Borrowed.Member b key plan) (host : b.admits oracle)
    (grant : b.program.agrees policy b.denials) (domain : m.profile.accepts xs)
    (args : m.defn.decl.params.read xs = some (ws,roots)) :
    Safe (permission b) (answersOf b oracle) (start (b.model oracle) key xs) world := by
  have found : (b.model oracle) key = some m.defn := m.body
  simp only [start,found,args]
  let site : Activation := ⟨m.defn,roots⟩
  let return_ := answersOf b oracle
  let e : Environment Activation ((b.imports m.defn).Allows roots) (return_ site) :=
    ⟨site,permission b,return_,rfl,rfl⟩
  have agreement := ok.agree (d := m.defn) (ctx := roots) (r := (b.model oracle).produces) host grant
    (Borrowed.Program.congr (b.model oracle)) (ok.total host grant)
  obtain ⟨mem,x⟩ := world
  have ready := m.valid.initial (graph := b.graph) (policy := policy) (m := mem) (host := x) (Borrowed.Formals.given args) domain
  exact m.valid.sound.safe agreement e ready

theorem canAsk (ok : b.Closed) (allows : permission b site req args) {x : World σ}
    (native : ∀ {name f}, enabled → req = .foreign f → HostFrame.offered b.graph name = some f →
      args.length = f.formals.length → ∃ v z, f.response oracle args x v z)
    (choose : ∀ g n, req = .launch g n → ∃ v z, Launch.provider oracle arbiter (b.program.grant g n) x v z) :
    ∃ child z, dispatch (b.model oracle) site req args x child z := by
  cases allows
  case call _ picked provided =>
    obtain ⟨n,loans,k,rfl,src,m,lends,rfl⟩ := ok.imported picked
    exact ⟨_,_,k,m.defn,_,src,m.body,lends,provided,rfl,rfl⟩
  case access name kind d yes given =>
    let pair := (Borrowed.Channel.host enabled oracle).perform kind d x args
    exact ⟨_,pair.2,pair.1,⟨yes,d,given,rfl⟩,rfl⟩
  case launch g n =>
    obtain ⟨v,t,h⟩ := choose g n rfl
    exact ⟨.done v,t,v,h,rfl⟩
  case foreign picked size =>
    cases enabled
    · cases picked
    · obtain ⟨val,z,found⟩ := native rfl rfl (HostFrame.public_service picked).1 size
      exact ⟨.done val,z,val,⟨rfl,found⟩,rfl⟩

private theorem available (ok : b.Closed) (native : enabled → Responsive b.graph oracle) (choose : Launch.Responsive oracle arbiter)
    (allows : permission b site req args) : ∃ child z, dispatch (b.model oracle) site req args x child z := by
  exact canAsk ok allows (fun en _ picked size => native en picked args size x) (fun g n _ => choose.answer x (b.program.grant g n))

private theorem child (ok : b.Closed) (host : b.admits oracle) (grant : b.program.agrees policy b.denials)
    (allows : permission b site req args) (open_ : dispatch (b.model oracle) site req args x c s) :
    Safe (permission b) (answersOf b oracle) c s := by
  cases req
  case procedure =>
    cases allows with
    | call picked values valid =>
      obtain ⟨_,_,k,eq,src,m,_,rfl⟩ := ok.imported picked
      cases eq
      obtain ⟨_,_,_,found,decl,_,actual,rfl,rfl⟩ := open_
      cases Option.some.inj (src.symm.trans found)
      cases Option.some.inj (m.body.symm.trans decl)
      cases Option.some.inj (values.symm.trans actual)
      obtain ⟨ws,env,prepared⟩ := Borrowed.Formals.provided values
      exact member ok m host grant valid prepared
  all_goals
    obtain ⟨_,_,rfl⟩ := open_
    exact .done

theorem prefix_safe (ok : b.Closed) (m : Borrowed.Member b key plan) (host : b.admits oracle)
    (grant : b.program.agrees policy b.denials) (fits : m.profile.accepts xs) (args : Borrowed.aligned m.proc xs)
    (run : Path (dispatch (b.model oracle)) (start (b.model oracle) key xs) w c z) :
    Safe (permission b) (answersOf b oracle) c z := by
  obtain ⟨⟨vals,roots⟩,given⟩ := Option.isSome_iff_exists.mp (m.valid.carriers.aligned.mpr args)
  exact Safe.reaches (send := dispatch (b.model oracle)) (child ok host grant) answers (member ok m host grant fits given) run

theorem controlled_member (choose : Launch.Responsive oracle arbiter) (ok : b.Closed) (m : Borrowed.Member b key plan) (host : b.admits oracle)
    (active : enabled → Responsive b.graph oracle) (grant : b.program.agrees policy b.denials)
    (fits : m.profile.accepts xs) (args : Borrowed.aligned m.proc xs) :
    Ready (b.model oracle) key xs world := by
  let svc : Handles (dispatch (b.model oracle)) (permission b) (answersOf b oracle) :=
    ⟨available ok active choose,child ok host grant,answers⟩
  obtain ⟨⟨vals,roots⟩,ok_⟩ := Option.isSome_iff_exists.mp (m.valid.carriers.aligned.mpr args)
  intro _ _ h
  exact (member ok m host grant fits ok_).progress svc h

theorem member_ready {b : Borrowed.Family enabled} (ok : b.Closed) (m : Borrowed.Member b key plan) (host : b.admits oracle)
    (active : enabled → Responsive b.graph oracle) (grant : b.program.agrees policy b.denials)
    (fits : m.profile.accepts xs) (args : Borrowed.aligned m.proc xs) :
    Ready (b.model oracle) key xs world :=
  controlled_member .direct_ ok m host active grant fits args

end SmallStep

end Vive.Compiler.Correspondence.Lexical
