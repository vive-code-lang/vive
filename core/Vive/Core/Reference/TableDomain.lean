-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Machine
import Vive.Core.TableDomain
import Vive.Core.StoredWordBounds

/-! An out-of-domain call reaches the ordinary return instruction in
    finitely many reference-machine steps with the incoming ordinal and
    memory intact. A separate result stays vacant. This covers both local
    scratch operations and literal calls. -/
namespace Vive.Core.TableDomain
open Reference Reference.Machine

private def Kind.holds (k : Kind) (index : UInt64) (v : Option Value) : Prop :=
  match k with
  | .unknown => True
  | .ordinal => v = some (.word index)
  | .word => ∃ n, v = some (.word n)
  | .array => ∃ xs, v = some (.record xs)

  | .value => ∃ x, v = some x
  | .empty => v = some (.record [])
  | .field head tail => ∃ x xs, v = some (.record (x::xs)) ∧
      head.holds index (some x) ∧ tail.holds index (some (.record xs))

private theorem Kind.present {k : Kind} (live : k ≠ .unknown) (hit : k.holds index v) :
    ∃ x, v = some x := by
  cases k with
  | unknown => exact (live rfl).elim
  | ordinal => exact ⟨_,hit⟩
  | word => obtain ⟨_,h⟩ := hit; exact ⟨_,h⟩
  | array => obtain ⟨_,h⟩ := hit; exact ⟨_,h⟩
  | value => exact hit
  | empty => exact ⟨_,hit⟩
  | field => obtain ⟨_,_,h,_⟩ := hit; exact ⟨_,h⟩

private structure Matches (inPlace : Bool) (c : Context) (index : UInt64) (s : Slots) : Prop where
  first : c.firstLocal = if inPlace then 1 else 2
  size : c.cells.size = s.size
  input : s[0]? = some (some (.word index))
  output : inPlace = false → s[1]? = some none
  cell : ∀ {j : Nat} {k : Kind}, c.cells[j]? = some k → k.holds index s[j]?.join

private theorem Matches.write {k : Kind} {v : Option Value} (m : Matches inPlace c index s) (dst : Writable c i) (value : k.holds index v) :
    Matches inPlace (c.set! i k) index (s.set! i v) := by
  have small : i < s.size := m.size ▸ dst.2
  have lower := dst.1
  rw [m.first] at lower
  have i0 : i ≠ 0 := by split at lower <;> omega
  constructor
  · exact m.first
  · simpa [Context.set!] using m.size
  · simpa [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne i0] using m.input
  · intro separate
    rw [separate] at lower
    have i1 : i ≠ 1 := by simp at lower; omega
    simpa [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne i1] using m.output separate
  · intro j k' hj
    dsimp only [Context.set!] at hj
    by_cases same : i = j
    · subst j
      simp [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self, dst.2] at hj
      subst k'
      simpa [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self, small] using value
    · simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne same] at hj ⊢
      exact m.cell hj

private def inputs (index : UInt64) (inPlace : Bool) : Slots :=
  if inPlace then #[some (.word index)] else #[some (.word index),none]

private theorem Matches.start (q : CheckedProc) (index : UInt64) (inPlace : Bool) :
    Matches inPlace (initial q.decl.locals.length inPlace) index (entrySlots q (inputs index inPlace)) := by
  constructor
  · cases inPlace <;> rfl
  · cases inPlace <;> simp [initial,inputs,entrySlots] <;> omega
  · cases inPlace <;> simp [inputs,entrySlots]
  · rintro rfl
    simp [inputs,entrySlots]
  · intro j k hj
    cases j with
    | zero =>
      simp [initial,Array.getElem?_append_left] at hj
      subst k
      cases inPlace <;> simp [inputs,entrySlots,Kind.holds]
    | succ j =>
      simp [initial,Array.getElem?_append_right,Array.getElem?_replicate] at hj
      rw [← hj.2]
      trivial

private theorem liveKnown (s : Slots) (hit : s[i]?.join = some v) : liveAt s i = .ok v := by
  rw [liveAt,hit]

private theorem wordKnown (s : Slots) (hit : s[i]?.join = some (.word n)) :
    readArg s (.reg i) = .ok n := by
  rw [readArg,liveKnown s hit]
  rfl

private theorem Numeric.read (v : Numeric c a k) (m : Matches inPlace c index s) :
    ∃ n, readArg s a = .ok n ∧ k.holds index (some (.word n)) := by
  cases v with
  | lit => exact ⟨_,rfl,_,rfl⟩
  | ordinal h =>
    have hit := m.cell h
    simp only [Kind.holds] at hit
    exact ⟨index, wordKnown s hit, rfl⟩
  | word h =>
    obtain ⟨n,hit⟩ := m.cell h
    exact ⟨n, wordKnown s hit, n,rfl⟩

private theorem Numeric.live (v : Numeric c (.reg i) k) (m : Matches inPlace c index s) :
    ∃ n, liveAt s i = .ok (.word n) := by
  cases v with
  | ordinal h =>
    have hit := m.cell h
    simp only [Kind.holds] at hit
    exact ⟨index,liveKnown s hit⟩
  | word h =>
    obtain ⟨n,hit⟩ := m.cell h
    exact ⟨n, liveKnown s hit⟩

private theorem Gather.readFields (g : Gather src c fields k out)
    (source : Matches inPlace src index s) (m : Matches inPlace c index t) :
    ∃ vs, fields.mapM (liveAt s) = .ok vs ∧ k.holds index (some (.record vs)) ∧
      Matches inPlace out index (fields.foldl (fun slots i => slots.set! i none) t) := by
  induction g generalizing t with
  | nil => exact ⟨[],rfl,rfl,m⟩
  | cons dst cell live rest ih =>
    have known := source.cell cell
    obtain ⟨v,hit⟩ := Kind.present live known
    obtain ⟨vs,read,tail,final⟩ := ih (m.write dst (k:=.unknown) (v:=none) True.intro)
    refine ⟨v::vs,?_,⟨v,vs,rfl,?_,tail⟩,final⟩
    · simp [List.mapM_cons,liveKnown s hit,read,bind,Except.bind,pure,Except.pure]
    · rwa [hit] at known

private theorem Scatter.writeFields (f : Scatter c fields k out)
    (shape : k.holds index value) (m : Matches inPlace c index s) :
    ∃ vs, value = some (.record vs) ∧
      Matches inPlace out index ((fields.zip vs).foldl (fun t (i,v) => t.set! i (some v)) s) := by
  induction f generalizing value s with
  | nil => exact ⟨[],shape,m⟩
  | cons dst rest ih =>
    obtain ⟨v,vs,h,head,tail⟩ := shape
    obtain ⟨xs,same,final⟩ := ih tail (m.write dst head)
    have : vs = xs := Value.record.inj (Option.some.inj same)
    subst xs
    exact ⟨v::vs,h,final⟩

private theorem Local.effect (h : Local c op next) (m : Matches inPlace c index s) :
    (∃ t, runOp policy s mem op = .ok ⟨true,t,mem⟩ ∧ Matches inPlace next index t) ∨
    (mayRefuse op = true ∧ runOp policy s mem op = .ok ⟨false,s,mem⟩) := by
  cases h with
  | set dst src =>
    obtain ⟨n,read,val⟩ := src.read m
    exact .inl ⟨_, by simp [runOp,read,bind,Except.bind,pure,Except.pure], m.write dst val⟩
  | @bin _ _ _ _ _ fn dst lhs rhs =>
    obtain ⟨x,l,_⟩ := lhs.read m
    obtain ⟨y,r,_⟩ := rhs.read m
    exact .inl ⟨_, by simp [runOp,l,r,bind,Except.bind,pure,Except.pure], m.write dst ⟨fn.eval x y,rfl⟩⟩
  | @fill _ _ _ n dst src =>
    obtain ⟨x,read⟩ := src.live m
    exact .inl ⟨_, by simp [runOp,objectOp,read,bind,Except.bind,pure,Except.pure], m.write dst ⟨List.replicate n (.word x),rfl⟩⟩
  | @scalar i n op a b dst result =>
    exact .inl ⟨_, by simp [runOp,scalarResult,readInteger,result,bind,Except.bind,pure,Except.pure],
      m.write dst ⟨integerValue op.dst n,rfl⟩⟩
  | pack gather dst =>
    obtain ⟨vs,read,shape,final⟩ := gather.readFields m m
    exact .inl ⟨_,by simp [runOp,read,bind,Except.bind,pure,Except.pure],final.write dst shape⟩
  | unpack src cell scatter =>
    obtain ⟨vs,read,final⟩ := scatter.writeFields (m.cell cell) (m.write src (k:=.unknown) (v:=none) True.intro)
    exact .inl ⟨_,by simp [runOp,liveKnown s read,bind,Except.bind,pure,Except.pure],final⟩
  | clear dst => exact .inl ⟨_,rfl,m.write dst True.intro⟩
  | @exchange i arg _ j _ dst cell atIndex item src =>
    obtain ⟨xs,ha⟩ := m.cell cell
    have arr : liveAt s i = .ok (.record xs) := liveKnown s ha
    obtain ⟨n,read,_⟩ := atIndex.read m
    obtain ⟨x,value⟩ := src.live m
    cases hit : xs[n.toNat]? with
    | none => exact .inr ⟨rfl,by simp [runOp,arr,read,hit,bind,Except.bind,pure,Except.pure]⟩
    | some orig =>
      have first := m.write dst (k:=.array) ⟨xs.set n.toNat (.word x),rfl⟩
      have atItem : Writable (c.set! i .array) j := by simpa [Writable,Context.set!] using item
      exact .inl ⟨_,by simp [runOp,arr,read,hit,value,bind,Except.bind,pure,Except.pure], first.write (v:=some orig) atItem True.intro⟩

private abbrev here (q : CheckedProc) (pc : Nat) (s : Slots) : Frame := ⟨q,pc,s⟩

private theorem execNext (step : advance p policy f stack mem = .ok (.next next after mem)) :
    exec p policy (fuel+1) f stack mem = exec p policy fuel next after mem := by
  simp [exec,step,bind,Except.bind,pure,Except.pure]

private theorem execDenial {q : CheckedProc} {pc : Nat} (deny : q.code[pc]? = some (.ret false)) :
    exec p policy 1 (here q pc s) [] mem = .ok (.returned false s,mem) := by
  simp [exec,advance,deny,bind,Except.bind,pure,Except.pure]

private theorem lookupStep (q : CheckedProc) (s : Slots)
    (atRead : q.code[pc]? = some (.step (.lookup i table) yes no))
    (index : s[i]?.join = some (.word x)) (outside : table.words.size ≤ x.toNat) :
    advance p policy (here q pc s) stack mem = .ok (.next (here q no s) stack mem) := by
  have read : readArg s (.reg i) = .ok x := wordKnown s index
  simp [advance,atRead,runOp,read,Array.getElem?_eq_none outside,bind,Except.bind,pure,Except.pure]

private theorem restoreOne (s : Slots) (atSlot : s[j]? = some v) :
    ((s.set! j none).set! j v) = s := by
  obtain ⟨h,eq⟩ := Array.getElem?_eq_some_iff.mp atSlot
  simp only [Array.set!_eq_setIfInBounds,Array.setIfInBounds_setIfInBounds]
  subst v
  simp [Array.setIfInBounds,h,Array.set_getElem_self]

private theorem Getter.exec (g : Getter p count name) (q : CheckedProc) (s : Slots)
    (called : q.code[pc]? = some (.step (.call name [] [i] []) yes no))
    (input : s[i]?.join = some (.word x)) (outside : count ≤ x.toNat)
    (reject : q.code[no]? = some (.ret false)) :
    Machine.exec p policy 4 (here q pc s) [] mem = .ok (.returned false s,mem) := by
  cases g with
  | @intro callee failure _ _ target _ native read fits deny =>
    have value : s[i]? = some (some (.word x)) := by
      cases h : s[i]? <;> simp [h] at input ⊢
      exact input
    obtain ⟨bound,atValue⟩ := Array.getElem?_eq_some_iff.mp value
    have present : s[i]! = some (.word x) := by rw [getElem!_pos s i bound,atValue]
    let child := entrySlots callee #[some (.word x)]
    have entry : child[0]?.join = some (.word x) := by simp [child,entrySlots]
    have loc : child[0]! = some (.word x) := by simp [child,entrySlots]
    have looks : findProc p name = .ok callee := by rw [findProc,target]
    have concrete : callee.decl.nativeLeaf = none := by simpa using native
    let k := Continuation.mk (here q pc (moveArgs s [i])) [i] [] yes no
    have call : advance p policy (here q pc s) [] mem = .ok (.next (here callee 0 child) [k] mem) := by
      simp [advance,called,prepare_empty,gatherArgs,present,looks,concrete,frame,k,child,bind,Except.bind,pure,Except.pure]
    have refused : advance p policy (here callee 0 child) [k] mem =
        .ok (.next (here callee failure child) [k] mem) :=
      lookupStep callee child read entry (Nat.le_trans fits outside)
    have restored : restoreArgs (moveArgs s [i]) [i] (restoreParents [] child) = s := by
      simpa [restoreArgs,restoreParents,moveArgs,loc] using restoreOne s value
    have resume : advance p policy (here callee failure child) [k] mem = .ok (.next (here q no s) [] mem) := by
      simp [advance,deny,k,restored,bind,Except.bind,pure,Except.pure]
    rw [execNext call,execNext refused,execNext resume]
    exact execDenial reject

private theorem Local.advance (h : Local c op next) (q : CheckedProc)
    (source : q.code[pc]? = some (.step op yes no))
    (effect : runOp policy s mem op = .ok ⟨ok,t,mem⟩) :
    Machine.advance p policy (here q pc s) [] mem =
      .ok (.next (here q (if ok then yes else no) t) [] mem) := by
  cases h <;> simp [Machine.advance,source,effect,bind,Except.bind,pure,Except.pure]

private theorem exterior_read (hit : exterior c count arg = some (lo,hi)) (m : Matches inPlace c x s)
    (outside : count ≤ x.toNat) : ∃ n, readArg s arg = .ok n ∧ lo ≤ n ∧ n ≤ hi := by
  cases arg with
  | lit v =>
    cases Option.some.inj hit
    exact ⟨_,rfl,by simp,by simp⟩
  | reg i =>
    by_cases ordinal : c.cells[i]? = some .ordinal
    · simp only [exterior,if_pos ordinal,Option.some.injEq] at hit
      cases hit
      have cell := m.cell ordinal
      refine ⟨x,wordKnown s cell,?_,?_⟩
      · rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat']
        exact Nat.le_trans (Nat.mod_le _ _) outside
      · rw [UInt64.le_iff_toNat_le]
        exact Nat.le_of_lt_succ x.toNat_lt
    · simp [exterior,ordinal] at hit

private theorem exterior_effect (known : exteriorTest c count cmp a b = some take)
    (m : Matches inPlace c x s) (outside : count ≤ x.toNat) :
    runOp policy s mem (.cmp cmp a b) = .ok ⟨take,s,mem⟩ := by
  obtain ⟨⟨al,ah⟩,left,rest⟩ := Option.bind_eq_some.mp known
  obtain ⟨⟨bl,bh⟩,right,edge⟩ := Option.bind_eq_some.mp rest
  obtain ⟨u,ru,ul,uh⟩ := exterior_read left m outside
  obtain ⟨v,rv,vl,vh⟩ := exterior_read right m outside
  have e := IR.Cmp.onIntervals_sound ul uh vl vh edge
  simp [runOp,ru,rv,e,bind,Except.bind,pure,Except.pure]

private theorem Fails.refusal (h : Fails p q count pc c)
    (outside : count ≤ x.toNat) (m : Matches inPlace c x s) :
    ∃ fuel out, Machine.exec p policy fuel (here q pc s) [] mem = .ok (.returned false out,mem) ∧
      out[0]? = some (some (.word x)) ∧ (inPlace = false → out[1]? = some none) := by
  induction h generalizing s with
  | deny ret => exact ⟨1,s,execDenial ret,m.input,m.output⟩
  | test source known _ ih =>
    obtain ⟨f,out,ran,input,output⟩ := ih m
    refine ⟨f+1,out,?_,input,output⟩
    simpa [Machine.exec,Machine.advance,source,exterior_effect known m outside,bind,Except.bind,pure,Except.pure] using ran
  | read source index fits deny =>
    refine ⟨2,s,?_,m.input,m.output⟩
    rw [execNext (lookupStep q s source (m.cell index) (Nat.le_trans fits outside))]
    exact execDenial deny
  | call source index lookup deny =>
    exact ⟨4,s,lookup.exec q s source (m.cell index) outside deny,m.input,m.output⟩
  | step source step deny _ ih =>
    rcases step.effect (policy:=policy) (mem:=mem) m with ⟨t,effect,matchNext⟩ | ⟨may,effect⟩
    · obtain ⟨fuel,out,exec,a,b⟩ := ih matchNext
      refine ⟨fuel+1,out,?_,a,b⟩
      rw [execNext (step.advance q source effect)]
      exact exec
    · refine ⟨2,s,?_,m.input,m.output⟩
      rw [execNext (step.advance q source effect)]
      exact execDenial (deny may)

/-- The negative continuation is reached with the original two-argument
    frame. In particular this establishes termination, ordinary refusal
    and memory preservation for all words outside the computed prefix. -/
theorem Outside.refusal (h : Outside p q count) (outside : count ≤ x.toNat) :
    ∃ fuel out, Machine.exec p policy fuel (frame q #[some (.word x),none]) [] mem =
      .ok (.returned false out,mem) ∧ out[0]? = some (some (.word x)) ∧ out[1]? = some none := by
  obtain ⟨fuel,out,ran,input,vacant⟩ := Fails.refusal (policy:=policy) (mem:=mem) h outside (Matches.start q x false)
  exact ⟨fuel,out,ran,input,vacant rfl⟩

/-- An in-place worker leaves the live input intact on refusal. -/
theorem Outside.inPlace (h : Outside p q count true) (outside : count ≤ x.toNat) :
    ∃ fuel out, Machine.exec p policy fuel (frame q #[some (.word x)]) [] mem =
      .ok (.returned false out,mem) ∧ out[0]? = some (some (.word x)) := by
  obtain ⟨fuel,out,ran,input,_⟩ := Fails.refusal (policy:=policy) (mem:=mem) h outside (Matches.start q x true)
  exact ⟨fuel,out,ran,input⟩

end Vive.Core.TableDomain
