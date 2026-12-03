-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Alloc.Model

/-! Track both requests and the release following a second
    denial. The capacity slot is preserved in all paths. -/
namespace Vive.Core.Reference.Library.WordSet.Alloc

open Adapter
open WordDeque (Image)
inductive Mark where | cap | dirs | size | mask deriving DecidableEq
abbrev Status := Bool × Bool
def classify (x : Input) := ((sparse x).1,(directory (next x)).1)
abbrev Group := Sample classify
private theorem a (x : Group s) : (sparse x.val).1 = s.1 := congrArg Prod.fst x.property
private theorem b (x : Group s) : (directory (next x.val)).1 = s.2 := congrArg Prod.snd x.property
def env (x : Group s) : Env Mark Bool where
  scalar
    | .cap => x.val.cap.toUInt64 | .dirs => (dirs x.val.cap).toUInt64
    | .size => (words x.val.cap).toUInt64 | .mask => mask x.val.cap
  object d := if d then (dir (next x.val)).owner else (Image.empty x.val.cap).storage
  policy := x.val.policy
  memory
    | 0 => x.val.mem | 1 => (sparse x.val).2 | 2 => after (next x.val) | _ => charge (after (next x.val)) x.val.cap
abbrev Slot := Symbol Mark Bool
abbrev Frame := Template Mark Bool
def reg (n : Mark) : Slot := .word (.ref n)
private def start : Frame := #[.vacant,.vacant,reg .cap,.vacant]
private def done : Frame := #[.object false,.object true,reg .cap,reg .mask]
private def pat (s : Status) : Pattern Mark Bool :=
  let made := s.1 && s.2
  ⟨start,made,if made then done else start,if s.1 then if s.2 then 2 else 3 else 1⟩
private theorem meaning (s) (x : Group s) : (pat s).eval (env x)=spec x.val := by
  simp only [spec,output,final,ok,a x,b x]
  obtain ⟨a,b⟩ := s; cases a <;> cases b <;> rfl
private def getCells (s : Status) (f : Frame) (arg : f.number? v=some (.ref .cap)) :
    Adapter.Effect (env (s:=s)) (.sinit i v) f 0 :=
  ⟨s.1,if s.1 then f.set! i (.object false) else f,1,fun x => by
    have h := init (i:=i) x.val ((env x).arg arg)
    rw [a x] at h
    dsimp only; split <;> simp_all only [↓reduceIte,Env.put] <;> exact h⟩
private def getDir (s : Status) (f : Frame) (arg : f.number? v=some (.ref .size)) :
    Adapter.Effect (env (s:=s)) (.alloc i v) f 1 :=
  ⟨s.2,if s.2 then f.set! i (.object true) else f,2,fun x => by
    have h := alloc (i:=i) (next x.val) ((env x).arg arg)
    rw [b x] at h
    dsimp only; split <;> simp_all only [↓reduceIte,Env.put] <;> exact h⟩
private def rollback (s : Status) (f : Frame) (h : f.object? i=some false) :
    Adapter.Effect (env (s:=s)) (.releaseEmpty i) f 2 :=
  ⟨true,f.set! i .vacant,3,fun x => by
    dsimp only; rw [Env.put]; exact release ((env x).held h)⟩
private def prim (s : Status) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (env (s:=s)) op f m) :=
  match op,m with
  | .sinit _ v,0 => if h : f.number? v=some (.ref .cap) then some (getCells s f h) else none
  | .alloc _ v,1 => if h : f.number? v=some (.ref .size) then some (getDir s f h) else none
  | .releaseEmpty i,2 => if h : f.object? i=some false then some (rollback s f h) else none
  | _,_ => none

private def paths (p : Checked) : Cases spec Status Mark Bool p where
  all := [(false,false),(false,true),(true,false),(true,true)]
  covers := by rintro ⟨a,b⟩; cases a <;> cases b <;> decide
  classify := classify
  world _ := env
  pattern := pat
  meaning := meaning
  reader s := {
    primitive := prim s
    calculate op l r := match op,l,r with
      | .add,.ref .cap,.ref .cap => some ⟨.ref .dirs,fun _ => (UInt64.ofNat_add ..).symm⟩
      | .add,.ref .dirs,.ref .cap => some ⟨.ref .size,fun _ => (UInt64.ofNat_add ..).symm⟩
      | .sub,.ref .dirs,.lit n => if h : n=1 then some ⟨.ref .mask,fun _ => by subst n; rfl⟩ else none
      | _,_,_ => none }
abbrev Worker (p : Checked) (q : CheckedProc) := Implementation spec p q
def raw? (p : Checked) (q : CheckedProc) : Option (Worker p q) := (paths p).certify? q

end Vive.Core.Reference.Library.WordSet.Alloc
