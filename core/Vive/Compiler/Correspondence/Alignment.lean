-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Link
import Vive.Analysis.Reachable
import Vive.Core.Reference.Refusal

/-! Check reachable pairs of instructions. Specialization can insert
    unconditional jumps and remove dead blocks or unreachable refusals. -/
namespace Vive.Compiler.Correspondence.Alignment
open Core Reference Reference.Machine Analysis.Reachable

def skip (q : CheckedProc) : Nat → Nat → Nat
  | 0,pc => pc
  | k+1,pc => match q.code[pc]? with
    | some (.jump dst) => skip q k dst
    | _ => pc

def head (q : CheckedProc) (pc : Nat) := skip q q.code.size pc

private theorem prepend (steps : Nat)
    (done : Provider.Execution graph policy oracle ⟨q,skip q steps pc,s⟩ stack m state out final host) :
    Provider.Execution graph policy oracle ⟨q,pc,s⟩ stack m state out final host := by
  induction steps generalizing pc with
  | zero => exact done
  | succ k ih =>
    simp only [skip] at done
    split at done
    · rename_i dst h
      apply Provider.Execution.next _ (ih done)
      exact .ordinary (by simp [advance,h,pure,Except.pure])
    · exact done

/-- A call can use either edge on a failed window or an external return.
    For a local call, returning false needs a refusal PC on both sides. -/
def refusal (left right : Checked) : Op → Bool
  | op@(.scalar ..) | op@(.divmod ..) => op.canTakeFailure
  | .call n _ _ [] =>
    match left.findProc? n,right.findProc? n with
    | some a,some b => a.decl.nativeLeaf.isSome || b.decl.nativeLeaf.isSome ||
        (a.code.any (· matches .ret false) && b.code.any (· matches .ret false))
    | _,_ => true
  | _ => true

private def branches (left right : Checked) (op : Op) (y n y' n' : Nat) :=
  if (y = n ∧ y' = n') ∨ refusal left right op = false then [(y,y')]
  else [(y,y'),(n,n')]

def edges (left right : Checked) (a b : CheckedProc) (pc : Nat × Nat) :
    Result (List (Nat × Nat)) := do
  let error := fun _ => s!"{a.decl.name} PC {pc.1}/{pc.2}: specialized operations or outcomes differ"
  match a.code[pc.1]? with
  | some (.jump dst) => return [(dst,pc.2)]
  | some (.step op yes no) =>
    let some (.step other y z) := b.code[head b pc.2]? | throw (error ())
    unless op = other do throw (error ())
    return branches left right op yes no y z
  | some instr =>
    unless b.code[head b pc.2]? = some instr do throw (error ())
    return []
  | none => throw (error ())

theorem edges_congr {a : CheckedProc} {pc : Nat × Nat} (flags : ∀ op y z, a.code[pc.1]? = some (.step op y z) → refusal p q op = refusal p' q' op) :
    edges p q a b pc = edges p' q' a b pc := by
  unfold edges
  cases hit : a.code[pc.1]? with
  | none => rfl
  | some ins =>
    cases ins <;> try rfl
    have same := flags _ _ _ hit
    simp only [branches, same]

abbrev Point (p q : Checked) (a b : CheckedProc) (i j : Nat) :=
  Reach [(0,0)] (edges p q a b) (i,j)

abbrev Header (names : List String) (a b : CheckedProc) :=
  Link.SameFrame a.decl b.decl ∧ a.decl.nativeLeaf = b.decl.nativeLeaf ∧
    Link.SameBoundary id a.decl b.decl ∧ (∀ cb ∈ a.decl.callback, cb.1 ∈ names) ∧
    ∀ n ∈ a.code.toList.filterMap Link.target, n ∈ names

structure Body (p q : Checked) (names : List String) (a b : CheckedProc) : Prop where
  header : Header names a b
  visit : a.decl.nativeLeaf = none → ∀ i j, Point p q a b i j → ∃ more, edges p q a b (i,j) = .ok more

def checkBody (p q : Checked) (names : List String) (a b : CheckedProc) :
    Result (PLift (Body p q names a b)) := do
  if same : Header names a b then
    if foreign : a.decl.nativeLeaf.isSome then
      return ⟨⟨same,fun h => by simp [h] at foreign⟩⟩
    match scan : reachableFromRoots [(0,0)] (edges p q a b) with
    | .error e => throw e
    | .ok pairs =>
      return ⟨⟨same,fun _ i j paired => by
        obtain ⟨_,coverage,closed⟩ := reachableFromRoots_exact scan
        obtain ⟨cs,step,_⟩ := closed (i,j) ((coverage _).mpr paired)
        exact ⟨cs,step⟩⟩⟩
  else throw s!"{a.decl.name}: frame, provider contract, or set of callees differs"

abbrev Covered (p q : Checked) (names : List String) (n : String) :=
  ∃ a b, p.findProc? n = some a ∧ q.findProc? n = some b ∧ Body p q names a b

private def checkAll (p q : Checked) (names : List String) :
    (rest : List String) → Result (PLift (∀ n ∈ rest, Covered p q names n))
  | [] => .ok ⟨by simp⟩
  | n::ns => do
    match h : p.findProc? n, h' : q.findProc? n with
    | some a,some b =>
      let pair ← checkBody p q names a b
      let rest ← checkAll p q names ns
      return ⟨List.forall_mem_cons.mpr ⟨⟨a,b,h,h',pair.down⟩,rest.down⟩⟩
    | _,_ => throw s!"missing instantiated definition '{n}'"

structure Certificate (left right : Checked) (root : String) where
  names : List String
  rootMem : root ∈ names
  lookup : ∀ n ∈ names, Covered left right names n

def certifyNames (left right : Checked) (names : List String) (root : String) :
    Result (Certificate left right root) := do
  if h : root ∈ names then
    return ⟨names,h,(← checkAll left right names names).down⟩
  throw s!"missing linked root '{root}'"

def certify (left right : Checked) (root : String) : Result (Certificate left right root) :=
  certifyNames left right (left.procs.map (·.decl.name)) root

theorem certifyNames_eq (done : certifyNames p q names root = .ok cert) : cert.names = names := by
  unfold certifyNames at done
  split at done
  · obtain ⟨_,_,done⟩ := Result.bind_ok done
    cases done
    rfl
  · contradiction

theorem certify_names (done : certify p q root = .ok cert) :
    cert.names = p.procs.map (·.decl.name) := certifyNames_eq done

section
variable {p q : Checked} {names : List String} {a b : CheckedProc} {i j : Nat}

structure Site (p q : Checked) (names : List String) (a b : CheckedProc) (i j : Nat) : Prop where
  body : Body p q names a b
  local_ : a.decl.nativeLeaf = none
  reached : Point p q a b i j

private def targets (code : Array Instr) (can : Op → Bool) (pc : Nat) : Result (List Nat) :=
  match code[pc]? with
  | some (.step op y n) => .ok (if can op then [y,n] else [y])
  | some (.jump dst) => .ok [dst]
  | _ => .ok []

/-- Raw instructions have both exits. A resolved schedule can use
    a proof of its selected worker's refusal policy. -/
abbrev Live (code : Array Instr) (pc : Nat) (can : Op → Bool := fun _ => true) :=
  Reach [0] (targets code can) pc

theorem Live.entry : Live code 0 can := .root (by simp)

theorem Live.jump (h : Live code i can) (hit : code[i]? = some (.jump j)) : Live code j can :=
  .step h (show targets code can i = .ok [j] by simp [targets,hit]) (by simp)

theorem Live.choose (h : Live code i can) (hit : code[i]? = some (.step op y n))
    (next : j = y ∨ can op ∧ j = n) : Live code j can := by
  have edges : targets code can i = .ok (if can op then [y,n] else [y]) := by simp [targets,hit]
  apply Reach.step h edges
  cases ok : can op <;> simpa [ok] using next

theorem Live.branch (h : Live code i) (hit : code[i]? = some (.step op y n))
    (next : j = y ∨ j = n) : Live code j := h.choose hit (by simpa using next)

/-- Needed only for a command whose worker has no selected instance. -/
def unreachable (code : Array Instr) (pc : Nat) (can : Op → Bool := fun _ => true) : Bool :=
  (reachableFromRoots [0] (targets code can)).toOption.any fun reached => !reached.contains pc

theorem unreachable_sound (h : unreachable code i can = true) : ¬ Live code i can := by
  unfold unreachable at h
  cases found : reachableFromRoots [0] (targets code can) <;> simp [found,Except.toOption] at h
  intro visit
  exact h (((reachableFromRoots_exact found).2.1 _).mpr visit)

private theorem left_visit (h : Reach [(0,0)] (edges p q a b) pair) : Live a.code pair.1 := by
  induction h with
  | root mem =>
    cases List.mem_singleton.mp mem
    exact .entry
  | @step current cs child before hit member ih =>
    unfold edges at hit
    dsimp only at hit
    split at hit
    · rename_i k at_
      cases hit
      cases List.mem_singleton.mp member
      exact ih.jump at_
    · rename_i op y n at_
      split at hit <;> try contradiction
      split at hit <;> try contradiction
      cases hit
      apply ih.branch at_
      unfold branches at member
      split at member <;> simp at member
      · cases member; exact .inl rfl
      · rcases member with rfl|rfl <;> simp
    · split at hit <;> cases hit; contradiction
    · contradiction

theorem Site.live (s : Site p q names a b i j) : Live a.code i := left_visit s.reached

theorem Body.enter (pair : Body p q names a b) (local_ : a.decl.nativeLeaf = none) :
    Site p q names a b 0 0 := ⟨pair,local_,.root (by simp)⟩

private theorem Site.valid (s : Site p q names a b i j) :
    ∃ cs, edges p q a b (i,j) = .ok cs ∧ ∀ xy ∈ cs, Site p q names a b xy.1 xy.2 := by
  obtain ⟨cs,h⟩ := s.body.visit s.local_ _ _ s.reached
  exact ⟨cs,h,fun xy member => ⟨s.body,s.local_,.step s.reached h member⟩⟩

theorem Site.jump (s : Site p q names a b i j) (hit : a.code[i]? = some (.jump k)) :
    Site p q names a b k j := by
  obtain ⟨cs,h,here⟩ := s.valid
  simp [edges,hit,pure,Except.pure] at h
  exact here (k,j) (by simp [←h])

theorem Site.exit (s : Site p q names a b i j) (hit : a.code[i]? = some ins)
    (terminal : ins = .fault ∨ ∃ ok, ins = .ret ok) :
    b.code[head b j]? = some ins := by
  obtain ⟨_,h,_⟩ := s.valid
  rcases terminal with rfl|⟨_,rfl⟩ <;> simp only [edges,hit] at h <;> split at h <;>
    first | assumption | contradiction

theorem Site.step (s : Site p q names a b i j) (hit : a.code[i]? = some (.step op y z)) :
    ∃ l r, b.code[head b j]? = some (.step op l r) ∧ Site p q names a b y l ∧
      (refusal p q op = true → Site p q names a b z r) := by
  obtain ⟨_,h,here⟩ := s.valid
  simp only [edges,hit] at h
  split at h <;> try contradiction
  rename_i op' l r target
  split at h <;> try contradiction
  rename_i same
  subst op'
  cases h
  refine ⟨l,r,target,here (y,l) ?_,fun no => here (z,r) ?_⟩
  · unfold branches; split <;> simp
  · unfold branches; split <;> simp_all

theorem Body.calls {pc : Nat} (pair : Body p q names a b)
    (fetch : a.code[pc]? = some (.step (.call n ts xs ws) y z)) : n ∈ names := by
  apply pair.header.2.2.2.2
  exact List.mem_filterMap.mpr ⟨_,Array.mem_toList.mpr (Array.mem_of_getElem? fetch),rfl⟩

theorem Site.calls (s : Site p q names a b i j)
    (hit : a.code[i]? = some (.step (.call name ts args windows) y z)) : name ∈ names := s.body.calls hit

theorem refused (ran : runOp policy slots m op = .ok e) (fail : e.ok = false) :
    refusal p q op = true := by
  have possible := (runOp_outcome ran).resolve_left (by simp [fail])
  unfold refusal
  split <;> first | exact possible | rfl | cases ran

theorem preflight (bad : prepareCall slots args ws = .ok none) :
    refusal p q (.call name ts args ws) = true := by
  cases ws
  · simp [prepare_empty] at bad
  · rfl

theorem foreign (found : p.findProc? n = some a) (leaf : a.decl.nativeLeaf = some op) :
    refusal p q (.call n ts args ws) = true := by
  cases ws
  · simp only [refusal,found]; cases q.findProc? n <;> simp [leaf]
  · rfl

def canFail (a b : CheckedProc) := (.ret false : Instr) ∈ a.code ∧ (.ret false : Instr) ∈ b.code

theorem canFail.refusal (returned : canFail a b) (left : p.findProc? n = some a)
    (right : q.findProc? n = some b) : refusal p q (.call n ts args ws) = true := by
  have holds (d : CheckedProc) (hit : (.ret false : Instr) ∈ d.code) :
      d.code.any (· matches .ret false) = true :=
    Array.any_eq_true'.mpr ⟨_,hit,rfl⟩
  cases ws
  · simp only [Alignment.refusal,left,right,holds _ returned.1,holds _ returned.2,Bool.and_self,Bool.or_true]
  · rfl

theorem localRefusal {pc : Nat} (found : p.findProc? n = some a) (ret : a.code[pc]? = some (.ret false)) :
    refusal p p (.call n ts args ws) = true :=
  canFail.refusal ⟨Array.mem_of_getElem? ret,Array.mem_of_getElem? ret⟩ found found

end
/-- A continuation can use its refusal edge only when both corresponding
    callees visit a refusal return. Windows and providers are handled earlier. -/
inductive Stack (p q : Checked) (names : List String) :
    CheckedProc → CheckedProc → List Continuation → List Continuation → Prop
  | nil : Stack p q names a b [] []
  | push (yes : Site p q names a b y y')
      (no : canFail c d → Site p q names a b z z') (tail : Stack p q names a b ks ls) :
      Stack p q names c d
        (⟨⟨a,i,slots⟩,args,parents,y,z⟩::ks) (⟨⟨b,j,slots⟩,args,parents,y',z'⟩::ls)

private def unwind (m : Memory) (k : Continuation) :=
  k.caller.slots.foldr (fun s acc => s.elim acc (fun v => release v acc)) m

private theorem Stack.unwind (saved : Stack p q names a b ks ls) (m : Memory) :
    ks.foldl unwind m = ls.foldl unwind m := by
  induction saved generalizing m with
  | nil => rfl
  | push _ _ _ ih => exact ih _

inductive Related (p q : Checked) (names : List String) : Next → Next → Prop
  | stop (same : Link.outcome out = Link.outcome final) : Related p q names (.stop out m) (.stop final m)
  | next (site : Site p q names a b i j) (saved : Stack p q names a b ks ls) :
      Related p q names (.next ⟨a,i,slots⟩ ks m) (.next ⟨b,j,slots⟩ ls m)

private abbrev Matched (p q : Checked) (names : List String) (policy : RunPolicy)
    (oracle : Provider.Oracle σ) (instr : Option Instr) (b : CheckedProc) (j : Nat) (slots : Slots)
    (ls : List Continuation) (m : Memory) (start : σ) (left : Next) (host : σ) :=
  ((∃ k, instr = some (.jump k)) ∧ host = start ∧ Related p q names left (.next ⟨b,j,slots⟩ ls m)) ∨
    ∃ right, Provider.Step q policy oracle ⟨b,head b j,slots⟩ ls m start right host ∧ Related p q names left right

private theorem matched (lookup : ∀ n ∈ names, Covered p q names n)
    (site : Site p q names a b i j) (stack : Stack p q names a b ks ls)
    (ran : Provider.Step p policy oracle ⟨a,i,s⟩ ks m start left host) :
    Matched p q names policy oracle a.code[i]? b j s ls m start left host := by
  cases ran with
  | foreign call =>
    cases call with
    | dispatch fetch prepared resolved native observed =>
      dsimp only at fetch
      obtain ⟨l,r,hit,yes,no⟩ := site.step fetch
      obtain ⟨c,d,h,h',same⟩ := lookup _ (site.calls fetch)
      simp only [findProc,h,Except.ok.injEq] at resolved
      subst c
      have target := same.header.2.1.symm.trans native
      refine .inr ⟨_,.foreign (.dispatch hit prepared (by simp only [findProc,h']) target observed),?_⟩
      apply Related.next _ stack
      split
      · exact yes
      · exact no (foreign h native)
  | ordinary ran =>
    cases h : a.code[i]? with
    | none => simp [advance,h,throw] at ran
    | some ins =>
      cases ins with
      | jump dst =>
        simp only [advance,h,pure,Except.pure,Except.ok.injEq] at ran
        subst left
        exact .inl ⟨⟨dst,rfl⟩,rfl,.next (site.jump h) stack⟩
      | fault =>
        have hit := site.exit h (.inl rfl)
        simp only [advance,h,pure,Except.pure,Except.ok.injEq] at ran
        subst left
        apply Or.inr
        refine ⟨_,.ordinary (by simp only [advance,hit,pure,Except.pure];rfl),?_⟩
        change Related p q names (.stop _ (ks.foldl unwind _)) (.stop _ (ls.foldl unwind _))
        rw [stack.unwind]
        exact .stop rfl
      | ret ok =>
        have hit := site.exit h (.inr ⟨ok,rfl⟩)
        cases stack with
        | nil =>
          simp only [advance,h,pure,Except.pure,Except.ok.injEq] at ran
          subst left
          exact .inr ⟨_, .ordinary (by simp only [advance,hit,pure,Except.pure]),.stop rfl⟩
        | push yes no tail =>
          simp only [advance,h,pure,Except.pure,Except.ok.injEq] at ran
          subst left
          refine .inr ⟨_,.ordinary (by simp only [advance,hit,pure,Except.pure];rfl),.next ?_ tail⟩
          cases ok
          · exact no ⟨Array.mem_of_getElem? h,Array.mem_of_getElem? hit⟩
          · exact yes
      | step op y z =>
        obtain ⟨l,r,hit,yes,no⟩ := site.step h
        let ordinary := fun (d : CheckedProc) (ks : List Continuation) (y z : Nat) => do
          let e ← runOp policy s m op
          return Next.next ⟨d,if e.ok then y else z,e.slots⟩ ks e.mem
        have primitive (run : ordinary a ks y z = .ok left)
            (action : advance q policy ⟨b,head b j,s⟩ ls m = ordinary b ls l r) :
            Matched p q names policy oracle (some (.step op y z)) b j s ls m start left start := by
          obtain ⟨e,raw,done⟩ := Result.bind_ok run
          cases done
          refine .inr ⟨_,.ordinary (by rw [action];simp only [ordinary,raw,bind,Except.bind,pure,Except.pure];rfl),.next ?_ stack⟩
          cases edge : e.ok
          · exact no (refused raw edge)
          · exact yes
        cases op <;> try exact primitive (by simpa only [advance,h] using ran) (by simp only [advance,hit]; rfl)
        case call n ts args windows =>
          obtain ⟨c,d,lhs,rhs,pair⟩ := lookup _ (site.calls h)
          simp only [advance,h] at ran
          obtain ⟨input,prepared,step⟩ := Result.bind_ok ran
          cases input with
          | none =>
            cases step
            refine .inr ⟨_,.ordinary ?_,.next (no (preflight prepared)) stack⟩
            simp [advance,hit,prepared,bind,Except.bind,pure,Except.pure]
          | some vals =>
            obtain ⟨inputs,parents⟩ := vals
            simp only [findProc,lhs,bind,Except.bind] at step
            by_cases local_ : c.decl.nativeLeaf = none
            · simp only [local_,Option.isSome_none,Bool.false_eq_true,↓reduceIte,pure,Except.pure,
                Except.ok.injEq] at step
              subst left
              have internal := pair.header.2.1.symm.trans local_
              refine .inr ⟨_,.ordinary (by
                simp only [advance,hit,prepared,findProc,rhs,internal,Option.isSome_none,
                  bind,Except.bind,pure,Except.pure,Bool.false_eq_true,↓reduceIte]
                rfl),?_⟩
              unfold frame
              rw [Link.entrySlots_eq pair.header.1 inputs]
              exact .next (pair.enter local_) (.push yes (fun may => no (may.refusal lhs rhs)) stack)
            · simp [Option.isSome_iff_ne_none,local_,throw] at step

/-- Only an unconditional jump can disappear. Every other step performs
    a corresponding step after the intervening jumps on the right. -/
theorem Site.advance (site : Site p q names a b i j)
    (lookup : ∀ n ∈ names, Covered p q names n) (stack : Stack p q names a b ks ls)
    (ran : Provider.Step p policy oracle ⟨a,i,s⟩ ks m start left host)
    (action : ∀ dst, a.code[i]? ≠ some (.jump dst)) :
    ∃ right, Provider.Step q policy oracle ⟨b,head b j,s⟩ ls m start right host ∧
      Related p q names left right := by
  rcases matched lookup site stack ran with ⟨⟨k,hit⟩,_⟩ | result
  · exact (action k hit).elim
  · exact result

private theorem simulate (lookup : ∀ n ∈ names, Covered p q names n)
    (actual : Provider.Execution p policy oracle f ks m start result final host)
    (aligned : Site p q names f.proc b f.pc j) (stack : Stack p q names f.proc b ks ls) :
    ∃ r, Provider.Execution q policy oracle ⟨b,j,f.slots⟩ ls m start r final host ∧
      Link.outcome result = Link.outcome r := by
  induction actual generalizing b j ls with
  | stop last =>
    rcases matched lookup aligned stack last with ⟨_,_,bad⟩ | ⟨_,other,same⟩
    · cases bad
    · cases same with
      | stop eq => exact ⟨_,prepend _ (.stop other),eq⟩
  | next first _ ih =>
    rcases matched lookup aligned stack first with ⟨_,rfl,same⟩ | ⟨_,other,same⟩
    · cases same with
      | next site tail => exact ih site tail
    · cases same with
      | next site tail =>
        obtain ⟨answer,rest,eq⟩ := ih site tail
        exact ⟨answer,prepend _ (.next other rest),eq⟩

/-- Each ordinary return or unwound fault corresponds to a run at the same
    initial and final memories and external states. The oracle may record the
    full call trace. Pure control transfers can cost different amounts of fuel. -/
theorem Certificate.run (cert : Certificate p q root)
    (before : p.findProc? root = some a) (after : q.findProc? root = some b)
    (local_ : a.decl.nativeLeaf = none)
    (actual : Provider.Execution p policy oracle (frame a args) [] m start answer final host) :
    ∃ r, Provider.Execution q policy oracle (frame b args) [] m start r final host ∧
      Link.outcome answer = Link.outcome r := by
  obtain ⟨_,_,left,right,h⟩ := cert.lookup root cert.rootMem
  cases Option.some.inj (left.symm.trans before)
  cases Option.some.inj (right.symm.trans after)
  unfold frame
  rw [←Link.entrySlots_eq h.header.1]
  exact simulate cert.lookup actual (h.enter local_) .nil

theorem Certificate.execute (cert : Certificate p q root)
    (before : p.findProc? root = some a) (after : q.findProc? root = some b)
    (local_ : a.decl.nativeLeaf = none)
    (actual : exec p policy fuel (frame a args) [] m = .ok (answer,final)) :
    ∃ count other, exec q policy count (frame b args) [] m = .ok (other,final) ∧
      Link.outcome answer = Link.outcome other := by
  obtain ⟨_,run,same⟩ := cert.run before after local_
    (Provider.Execution.of_exec (oracle := Provider.closed) (host := ()) actual)
  obtain ⟨_,n,h⟩ := run.closed
  exact ⟨n,_,h,same⟩

end Vive.Compiler.Correspondence.Alignment
