-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.BooleanMasks
import Vive.Core.LiteralBranchBounds
import Vive.Core.ReferenceHistory

namespace Vive.Core.BooleanMasks
open Reference Reference.Machine

abbrev Test := Nat → Cmp → Arg → Arg → Bool

def Predicate.eval (test : Test) : Predicate → Bool
  | .bit x => x
  | .test pc op x y pos => test pc op x y == pos
  | .join both l r => if both then l.eval test && r.eval test else l.eval test || r.eval test


theorem extend_eval (test : Test) (ready : Arg → Bool)
    (hit : extend? (.test pc op x y) side arm suffix = some v) :
    v.eval test = (if test pc op x y == side then arm.eval test else suffix.eval test) ∧
      v.ready ready = (ready x && ready y && arm.ready ready && suffix.ready ready) := by
  unfold extend? at hit
  split at hit <;> try contradiction
  rename_i both l r
  split at hit <;> try contradiction
  rename_i same
  have eq : r = suffix := of_decide_eq_true same
  subst suffix
  cases hit
  cases both <;> cases side <;> cases h : test pc op x y <;>
    simp [Predicate.eval,Predicate.ready,h,Bool.and_assoc]

theorem combine_eval (test : Test) (ready : Arg → Bool) (yes no : Predicate)
    (hit : combine? (.test pc op x y) yes no = some v) :
    v.eval test = (if test pc op x y then yes.eval test else no.eval test) ∧
      v.ready ready = (ready x && ready y && yes.ready ready && no.ready ready) := by
  unfold combine? at hit
  split at hit
  · rename_i a b
    split at hit <;> try contradiction
    rename_i diff
    cases hit
    cases a <;> cases b <;> simp_all [Predicate.eval,Predicate.ready]
  · rename_i a _
    cases hit
    cases a <;> cases h : test pc op x y <;> simp [Predicate.eval,Predicate.ready,h]
  · rename_i b _ _
    cases hit
    cases b <;> cases h : test pc op x y <;> simp [Predicate.eval,Predicate.ready,h]
  · cases lhs : extend? (.test pc op x y) true yes no with
    | some t =>
      have got := extend_eval test ready lhs
      simp [lhs] at hit
      subst v
      simpa using got
    | none =>
      simp [lhs] at hit
      have got := extend_eval test ready hit
      cases h : test pc op x y <;> simpa [h,Bool.and_left_comm,Bool.and_comm,Bool.and_assoc] using got

/-- At an instruction reached by the raw machine, use its comparison result.
    Predicates masked away by an earlier decision need no range facts. -/
def Agrees (p : CheckedProc) (policy : RunPolicy) (start s : Slots) (test : Test) : Prop :=
  ∀ pc op x y l r u v, Analysis.Visit (RawStep p policy) start pc s →
    p.code[pc]? = some (.step (.cmp op x y) l r) →
    readArg s x = .ok u → readArg s y = .ok v → test pc op x y = op.eval u v

def live (s : Slots) (x : Arg) := (readArg s x).isOk

private theorem read_live (ok : live s x) : ∃ v, readArg s x = .ok v := by
  cases h : readArg s x <;> simp_all [live,Except.isOk,Except.toBool]

def Steps (program : Checked) (policy : RunPolicy) (p : CheckedProc) (m : Memory)
    (stack : List Continuation) (pc : Nat) (s : Slots) (finish : Nat) (t : Slots) :=
  ∃ steps, ∀ fuel, exec program policy (steps+fuel) ⟨p,pc,s⟩ stack m =
    exec program policy fuel ⟨p,finish,t⟩ stack m

private theorem Steps.prepend (go : advance program policy ⟨p,pc,s⟩ stack m =
    .ok (.next ⟨p,next,s⟩ stack m)) (rest : Steps program policy p m stack next s finish t) :
    Steps program policy p m stack pc s finish t := by
  obtain ⟨n,h⟩ := rest
  refine ⟨1+n,fun fuel => ?_⟩
  rw [Nat.add_assoc,Nat.add_comm 1 (n+fuel)]
  simp only [exec,go,bind,Except.bind]
  exact h fuel

def Sound (p : CheckedProc) (pc : Nat) (c : Choice) :=
  ∀ program policy m stack test start s, Analysis.Visit (RawStep p policy) start pc s →
    Agrees p policy start s test → c.value.ready (live s) →
    Steps program policy p m stack pc s c.finish
      (s.set! c.dst (some (.word (if c.value.eval test then 1 else 0))))

private theorem Sound.branch (edge : p.code[pc]? = some (.step (.cmp op x y) l r))
    (yes : Sound p l a) (no : Sound p r b) (dst : a.dst = b.dst) (finish : a.finish = b.finish)
    (hit : combine? (.test pc op x y) a.value b.value = some value) :
    Sound p pc {a with lastTest := last,value} := by
  intro program policy m stack test start s path same ready
  obtain ⟨ev,ok⟩ := combine_eval test (live s) a.value b.value hit
  change value.ready (live s) at ready
  rw [ok] at ready
  obtain ⟨⟨⟨hx,hy⟩,ra⟩,rb⟩ := by simpa only [Bool.and_eq_true] using ready
  obtain ⟨u,ux⟩ := read_live hx
  obtain ⟨v,vy⟩ := read_live hy
  have eq := same pc op x y l r u v path edge ux vy
  let pick := test pc op x y
  have raw : runOp policy s m (.cmp op x y) = .ok ⟨pick,s,m⟩ := by
    simp [pick,eq,runOp,ux,vy,bind,pure,Except.bind,Except.pure]
  have go : advance program policy ⟨p,pc,s⟩ stack m =
      .ok (.next ⟨p,if pick then l else r,s⟩ stack m) := by
    simp [advance,edge,raw,bind,pure,Except.bind,Except.pure]
  have chosen : Analysis.Visit (RawStep p policy) start (if pick then l else r) s :=
    .next path (.op edge raw)
  apply Steps.prepend go
  change value.eval test = (if pick then _ else _) at ev
  cases h : pick <;> simp [h] at chosen ev
  · simpa [h,ev,dst,finish] using no program policy m stack test start s chosen same rb
  · simpa [h,ev] using yes program policy m stack test start s chosen same ra

private def Found (p : CheckedProc) (built : Table) :=
  ∀ pc v, built[pc]?.join = some v → Sound p pc v

private theorem found_find (all : Found p built) (hit : find? p wanted pc built = some c) :
    Sound p pc c := by
  unfold find? at hit
  split at hit
  · rename_i j edge
    intro program policy m stack test start s path same ready
    have go : advance program policy ⟨p,pc,s⟩ stack m = .ok (.next ⟨p,j,s⟩ stack m) := by
      simp [advance,edge,pure,Except.pure]
    exact Steps.prepend go (all j c hit program policy m stack test start s (.next path (.jump edge)) same ready)
  · obtain ⟨arm,_,next⟩ := Option.bind_eq_some.mp hit
    simp only [guard,bind,pure] at next
    split at next <;> try contradiction
    rename_i bit
    split at next <;> try contradiction
    cases next
    intro program policy m stack test start s _ _ _
    obtain ⟨n,_,_,exec⟩ := arm.exec_steps (program := program) (policy := policy) (m := m) (stack := stack) s
    refine ⟨n,?_⟩
    rcases Bool.or_eq_true_iff.mp bit with z | o
    · simpa [Predicate.eval,beq_iff_eq.mp z] using exec
    · simpa [Predicate.eval,beq_iff_eq.mp o] using exec
  · rename_i op x y l r edge
    obtain ⟨a,ha,t⟩ := Option.bind_eq_some.mp hit
    obtain ⟨b,hb,t⟩ := Option.bind_eq_some.mp t
    simp only [guard,bind,pure] at t
    split at t <;> try contradiction
    rename_i same
    simp only [Option.some_bind] at t
    obtain ⟨value,hv,done⟩ := Option.bind_eq_some.mp t
    cases done
    simp only [Bool.and_eq_true,beq_iff_eq] at same
    exact Sound.branch edge (all l a ha) (all r b hb) same.1.1 same.1.2 hv
  · contradiction

private theorem found_set (all : Found p built) (value : Sound p pc c) :
    Found p (built.set! pc (some c)) := by
  intro i v atI
  by_cases eq : pc = i
  · subst i
    by_cases inside : pc < built.size
    · simp [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self,inside] at atI
      cases atI
      exact value
    · simp [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self,inside] at atI
  · apply all i v
    simpa [Array.set!_eq_setIfInBounds,eq] using atI

private theorem found_build (n : Nat) (all : Found p built) :
    Found p (build p wanted n built roots).1 := by
  induction n generalizing built roots with
  | zero => exact all
  | succ n ih =>
    simp only [build]
    split
    · exact ih all
    · rename_i value hit
      exact ih (found_set all (found_find all hit))

private theorem found_empty (p : CheckedProc) (n : Nat) :
    Found p (Array.replicate n none) := by
  intro i v h
  by_cases inside : i < n <;> simp [Array.getElem?_replicate,inside] at h

private theorem Predicate.ready_imp (tree : Predicate) (imp : ∀ x, r x = true → q x = true)
    (h : tree.ready r) : tree.ready q := by
  induction tree with
  | bit => rfl
  | test pc op x y pos =>
    simp only [Predicate.ready,Bool.and_eq_true] at h ⊢
    exact ⟨imp x h.1,imp y h.2⟩
  | join both l r hl hr =>
    simp only [Predicate.ready,Bool.and_eq_true] at h ⊢
    exact ⟨hl h.1,hr h.2⟩

def Occupied (p : CheckedProc) (pc : Nat) (s : Slots) :=
  ∀ i, p.occupiedAt pc i → p.decl.slots.toArray[i]!.ty = .word → live s (.reg i)

private theorem choices_valid (hit : (choices p wanted)[pc]?.join = some v) :
    Sound p pc v ∧ ∀ s, Occupied p pc s → v.value.ready (live s) := by
  simp only [choices,Id.run,pure] at hit
  split at hit
  · simp at hit
  · have found := found_build (wanted := wanted) (roots := Array.replicate p.code.size none)
      p.code.size (found_empty p p.code.size)
    generalize build p wanted p.code.size (Array.replicate p.code.size none)
      (Array.replicate p.code.size none) = pair at hit found
    cases pair with
    | mk built roots =>
      simp only [Array.getElem?_mapIdx] at hit
      cases h : built[pc]? with
      | none => simp [h] at hit
      | some entry =>
        cases entry with
        | none => simp [h] at hit
        | some c =>
          simp [h,Option.filter] at hit
          obtain ⟨⟨_,words⟩,eq⟩ := hit
          subst v
          refine ⟨found pc c (by simp [h]),fun s occupied => Predicate.ready_imp _ ?_ words⟩
          intro x ok
          cases x with
          | lit => rfl
          | reg i =>
            simp only [Bool.and_eq_true,beq_iff_eq] at ok
            exact occupied i ok.1 (by simpa using ok.2)

/-- The ordinary C rewrite preserves the complete result of executing the
    comparison chain and its selected literal assignment. All eager reads
    are existing scalar words, even on arms that the source skips. -/
theorem choices_exec (hit : (choices p wanted)[pc]?.join = some v)
    (path : Analysis.Visit (RawStep p policy) start pc s) (inputs : Occupied p pc s)
    (same : Agrees p policy start s test) :
    Steps program policy p m stack pc s v.finish
      (s.set! v.dst (some (.word (if v.value.eval test then 1 else 0)))) := by
  obtain ⟨sound,ready⟩ := choices_valid hit
  exact sound program policy m stack test start s path same (ready s inputs)

end Vive.Core.BooleanMasks
