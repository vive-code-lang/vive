-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Progress

namespace FifoGroup
open Vive Language Standard

abbrev State := Machine Local Cut
abbrev Store := Shared 3
abbrev Config := State × Store
private abbrev rt := Standard.runtime 1 ticket

deriving instance DecidableEq for AtomicLibrary.Local
deriving instance DecidableEq for Publish.Raw
deriving instance DecidableEq for Language.Machine
private instance localEq : DecidableEq Local := inferInstance
private instance cutEq : DecidableEq Cut := inferInstance

private def finiteOp : Instr Op Cut → Bool
  | .prim (.inr _) _ _ => false
  | _ => true

def supported (p : Image Op Cut) : Bool := p.all fun proc => proc.all finiteOp

private theorem at_pc {p : Image Op Cut} (ok : supported p = true)
    {f pc : Nat} {i : Instr Op Cut} (hi : fetch p f pc = some i) : finiteOp i = true := by
  obtain ⟨row,atF,atI⟩ := Option.bind_eq_some.mp hi
  exact List.all_eq_true.mp (List.all_eq_true.mp ok row (List.mem_of_getElem? atF))
    i (List.mem_of_getElem? atI)

/-- The interpreter reads a path bit only at a pending join. By convention a
    missing bit selects the left child, just as a true bit does. -/
def paths : State → List (List Bool)
  | .calling _ _ _ _ _ c => if c.result?.isSome then [[]] else paths c
  | .joining _ _ _ _ left right => if (left.results right).isSome then [[]] else
      (paths left).map (true :: ·) ++ (paths right).map (false :: ·)
  | _ => [[]]

private def route : State → List Bool → List Bool
  | .calling _ _ _ _ _ c, path => if c.result?.isSome then [] else route c path
  | .joining _ _ _ _ left right, path => if (left.results right).isSome then [] else
      if path.head? == some false then false :: route right path.tail
      else true :: route left path.tail
  | _, _ => []

private theorem route_mem (s : State) (path : List Bool) : route s path ∈ paths s := by
  induction s generalizing path with
  | active | returned => simp [paths,route]
  | calling _ _ _ _ _ c ih =>
    cases h : c.result? <;> simp [route,paths,h,ih]
  | joining _ _ _ _ l r il ir =>
    cases joined : l.results r with
    | some => simp [route,paths,joined]
    | none =>
      cases side : (path.head? == some false) <;>
        simp [route,paths,joined,side,il,ir]

/-- A real scheduler turn in the supported System profile. -/
def sample (path : List Bool) (branch alloc io : Bool) : Turn Event :=
  ⟨path,branch,(alloc,io),0,{}⟩

private def normalize (s : State) (t : Turn Event) : Turn Event :=
  sample (route s t.path) t.branch t.env.1.1 t.env.1.2

private theorem dispatch_sample {i : Instr Op Cut} (ok : finiteOp i = true) (path : List Bool)
    (t : Turn Event) (f pc : Nat) (x : Local) (g : Store) :
    dispatch rt (sample path t.branch t.env.1.1 t.env.1.2) f pc x g i =
    dispatch rt t f pc x g i := by
  rcases t with ⟨pth,branch,⟨⟨alloc,io⟩,pub,txn⟩⟩
  cases i with
  | step op yes no => cases op with | inl op => rfl | inr op => contradiction
  | _ => rfl

/-- Every actual raw turn, including a poll of a blocked or returned child,
    has precisely the same successor as a finite representative. -/
theorem normalized_step {p : Image Op Cut} (ok : supported p = true)
    (s : State) (g : Store) (t : Turn Event) :
    step rt p (normalize s t) s g = step rt p t s g := by
  induction s generalizing t with
  | active f pc x =>
    cases hi : fetch p f pc with
    | none => simp [step,hi]
    | some i =>
      simpa [step,hi,normalize] using dispatch_sample (at_pc ok hi) (route (.active f pc x) t.path) t f pc x g
  | returned => rfl
  | calling f yes no k frame c ih =>
    cases hc : c.result? with
    | some v => cases v; simp [step,hc]
    | none =>
      simpa [step,hc,normalize,route] using (congrArg
        (fun v : Option Config => v.bind fun (c',h) => some (Machine.calling f yes no k frame c',h)) (ih t))
  | joining f yes no k l r il ir =>
    cases joined : l.results r with
    | some v => rcases v with ⟨⟨bl,x⟩,br,y⟩; simp [step,joined]
    | none =>
      cases side : (t.path.head? == some false) with
      | false =>
        simpa [step,joined,normalize,route,side,sample] using (congrArg
          (fun v : Option Config => v.bind fun (l',h) => some (Machine.joining f yes no k l' r,h)) (il {t with path := t.path.tail}))
      | true =>
        simpa [step,joined,normalize,route,side,sample] using (congrArg
          (fun v : Option Config => v.bind fun (r',h) => some (Machine.joining f yes no k l r',h)) (ir {t with path := t.path.tail}))

private def binary := [false,true]
private theorem bit_mem (v : Bool) : v ∈ binary := by cases v <;> simp [binary]

private def turns (s : State) : List (Turn Event) :=
  (paths s).flatMap fun path => binary.flatMap fun branch => binary.flatMap fun alloc =>
    binary.map fun io => sample path branch alloc io

private theorem normalized_mem (s : State) (t : Turn Event) : normalize s t ∈ turns s := by
  apply List.mem_flatMap.mpr ⟨_,route_mem s t.path,?_⟩
  apply List.mem_flatMap.mpr ⟨_,bit_mem t.branch,?_⟩
  apply List.mem_flatMap.mpr ⟨_,bit_mem t.env.1.1,?_⟩
  exact List.mem_map.mpr ⟨_,bit_mem t.env.1.2,rfl⟩

private def distinct [DecidableEq α] : List α → List α
  | [] => []
  | a :: tail => (distinct tail).insert a

private theorem mem_distinct [DecidableEq α] (a : α) (xs : List α) :
    a ∈ distinct xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [distinct]
  | cons h tail ih => simp [distinct,ih]

/-- One original interpreter step from a machine/store pair. -/
def tick (p : Image Op Cut) (c : Config) (t : Turn Event) : Option Config :=
  step rt p t c.1 c.2

private def outcomes (p : Image Op Cut) (c : Config) : List (Option Config) :=
  distinct ((turns c.1).map (tick p c))

private theorem outcome_mem {p : Image Op Cut} (ok : supported p = true) (c : Config) (t : Turn Event) :
    tick p c t ∈ outcomes p c := by
  apply (mem_distinct _ _).mpr
  exact List.mem_map.mpr ⟨_,normalized_mem c.1 t,normalized_step ok c.1 c.2 t⟩

/-- A changing turn is available even without an injected I/O error, for
    each possible allocation and branch input. The ready worker can differ. -/
private def ready (p : Image Op Cut) (c : Config) : Bool :=
  binary.all fun branch => binary.all fun alloc => (paths c.1).any fun path =>
    (tick p c (sample path branch alloc true)).any fun d => decide (d ≠ c)

def live (p : Image Op Cut) : Nat → Config → Bool
  | 0, c => c.1.result?.isSome
  | n+1, c => c.1.result?.isSome || (ready p c && (outcomes p c).all fun o =>
      o.any fun d => decide (d = c) || live p n d)

/-- Equivalent schedules can reach the same complete machine and store at
    the same depth. Check each such state once in that layer. -/
private def changed (xs : List (Option Config)) (c : Config) : List Config :=
  (xs.filterMap id).filter fun d => decide (d ≠ c)

private theorem local_all (xs : List (Option Config)) (c : Config) (f : Config → Bool) :
    (xs.all Option.isSome && (changed xs c).all f) =
      xs.all (fun x => x.any fun d => decide (d = c) || f d) := by
  induction xs with
  | nil => rfl
  | cons o tail ih =>
    cases o with
    | none => simp [changed]
    | some d =>
      by_cases same : d = c
      · subst d; simpa [changed] using ih
      · simp [changed,same] at ih ⊢
        rw [← ih]
        ac_rfl

private def nextFrom (p : Image Op Cut) (c : Config) : Option (List Config) :=
  if c.1.result?.isSome then some [] else
    let xs := outcomes p c
    if ready p c && xs.all Option.isSome then some (changed xs c) else none

private theorem one_level (p : Image Op Cut) (c : Config) (n : Nat) :
    (nextFrom p c).any (fun ds => ds.all (live p n)) = live p (n+1) c := by
  cases term : c.1.result?.isSome with
  | true => simp [nextFrom,live,term]
  | false =>
    cases isReady : ready p c with
    | false => simp [nextFrom,live,term,isReady]
    | true =>
      have h := local_all (outcomes p c) c (live p n)
      cases valid : (outcomes p c).all Option.isSome <;>
        simpa [nextFrom,live,term,isReady,valid] using h

private def collect (p : Image Op Cut) : List Config → Option (List Config)
  | [] => some []
  | c::cs => return (← nextFrom p c) ++ (← collect p cs)

private theorem collect_all (p : Image Op Cut) (f : Config → Bool) (cs : List Config) :
    (collect p cs).any (fun ds => ds.all f) = cs.all (fun c => (nextFrom p c).any fun ds => ds.all f) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases hc : nextFrom p c <;> cases ht : collect p cs <;> simp [collect,hc,ht,←ih,List.all_append]

private theorem all_distinct (cs : List Config) (f : Config → Bool) :
    (distinct cs).all f = cs.all f := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,mem_distinct]

def wave (p : Image Op Cut) : Nat → List Config → Bool
  | 0, cs => cs.all fun c => c.1.result?.isSome
  | n+1, cs => (collect p cs).any fun ds => wave p n (distinct ds)

theorem wave_exact (p : Image Op Cut) (n : Nat) (cs : List Config) :
    wave p n cs = cs.all (live p n) := by
  induction n generalizing cs with
  | zero => rfl
  | succ n ih =>
    simp only [wave,ih,all_distinct,collect_all,one_level]

@[local simp] private theorem wave_one (p : Image Op Cut) (n : Nat) (c : Config) :
    wave p n [c] = live p n c := by simp [wave_exact]


private theorem of_any {o : Option α} {test : α → Bool} (h : o.any test = true) :
    ∃ x, o = some x ∧ test x = true := by cases o <;> simp_all

theorem ready_path {p : Image Op Cut} {c : Config} {n : Nat}
    (cert : live p n c = true) (unfinished : c.1.result? = none) (branch alloc : Bool) :
    ∃ path ∈ paths c.1, ∃ d, tick p c (sample path branch alloc true) = some d ∧ d ≠ c := by
  cases n with
  | zero => simp [live,unfinished] at cert
  | succ n =>
    simp only [live,unfinished,Option.isSome_none,Bool.false_or] at cert
    have readyH := (Bool.and_eq_true_iff.mp cert).1
    have a := List.all_eq_true.mp readyH branch (bit_mem branch)
    have b := List.all_eq_true.mp a alloc (bit_mem alloc)
    obtain ⟨path,mem,hp⟩ := List.any_eq_true.mp b
    obtain ⟨d,hd,hc⟩ := of_any hp
    exact ⟨path,mem,d,hd,by simpa using hc⟩

theorem ready_worker {p : Image Op Cut} {c : Config} {n : Nat}
    (cert : live p n c = true) (unfinished : c.1.result? = none) (branch alloc : Bool) :
    ∃ path d, tick p c (sample path branch alloc true) = some d ∧ d ≠ c := by
  obtain ⟨path,_,d,changed⟩ := ready_path cert unfinished branch alloc
  exact ⟨path,d,changed⟩

private theorem next {p : Image Op Cut} {c : Config} {n : Nat} (ok : supported p = true)
    (cert : live p (n+1) c = true) (unfinished : c.1.result? = none) (t : Turn Event) :
    ∃ d, tick p c t = some d ∧ (d = c ∨ live p n d = true) := by
  simp only [live,unfinished,Option.isSome_none,Bool.false_or] at cert
  obtain ⟨_,all⟩ := Bool.and_eq_true_iff.mp cert
  have single := List.all_eq_true.mp all _ (outcome_mem ok c t)
  obtain ⟨d,hd,test⟩ := of_any single
  exact ⟨d,hd,by simpa using test⟩

private theorem finished_step {p : Image Op Cut} {c : Config}
    (finished : c.1.result?.isSome = true) (t : Turn Event) : tick p c t = some c := by
  rcases c with ⟨s,g⟩
  cases s <;> first | contradiction | rfl

private theorem run_cons_of {p : Image Op Cut} {c d z : Config} {t : Turn Event} {ts : List (Turn Event)}
    (did : tick p c t = some d) (ran : run rt p d.1 d.2 ts = some z) :
    run rt p c.1 c.2 (t::ts) = some z := by
  change (tick p c t >>= fun y => run rt p y.1 y.2 ts) = _
  simpa [did] using ran

/-- A reachable state keeps a certificate whose remaining budget can only
    decrease. An unproductive scheduler poll spends none of that budget. -/
theorem reachable_cert {p : Image Op Cut} (ok : supported p = true) {c : Config} {n : Nat}
    (cert : live p n c = true) (ts : List (Turn Event)) :
    ∃ d k, run rt p c.1 c.2 ts = some d ∧ k ≤ n ∧ live p k d = true := by
  induction ts generalizing c n with
  | nil => exact ⟨c,n,rfl,Nat.le_refl _,cert⟩
  | cons t rest ih =>
    cases ending : c.1.result? with
    | some out =>
      have st := finished_step (p:=p) (c:=c) (by simp [ending]) t
      obtain ⟨d,k,r,le,req⟩ := ih cert
      exact ⟨d,k,run_cons_of st r,le,req⟩
    | none =>
      cases n with
      | zero => simp [live,ending] at cert
      | succ n =>
        obtain ⟨d,st,h⟩ := next ok cert ending t
        rcases h with eq | advance
        · subst d
          obtain ⟨d,k,r,le,req⟩ := ih cert
          exact ⟨d,k,run_cons_of st r,le,req⟩
        · obtain ⟨z,k,r,le,req⟩ := ih advance
          exact ⟨z,k,run_cons_of st r,Nat.le_trans le (Nat.le_succ _),req⟩

/-- An unfinished state reached by any finite scheduler history always has a
    real ready worker for either branch and allocation choice under reliable I/O. -/
theorem no_stranded_prefix {p : Image Op Cut} (ok : supported p = true) {c : Config} {n : Nat}
    (cert : live p n c = true) (ts : List (Turn Event)) :
    ∃ d, run rt p c.1 c.2 ts = some d ∧
      (d.1.result? = none → ∀ branch alloc, ∃ path d',
        tick p d (sample path branch alloc true) = some d' ∧ d' ≠ d) := by
  obtain ⟨d,k,ran,_,still⟩ := reachable_cert ok cert ts
  exact ⟨d,ran,fun unfinished b a => ready_worker still unfinished b a⟩

/-- At a parked join, every live leaf is at an actual blocking FIFO primitive.
    A returned sibling is idle. A pending call return or join is scheduler work. -/
private def waitingTree (p : Image Op Cut) : State → Store → Bool
  | .active f pc x, g => FifoProgress.waiting p (.active f pc x) g
  | .returned _ _, _ => true
  | .calling _ _ _ _ _ c, g => c.result?.isNone && waitingTree p c g
  | .joining _ _ _ _ l r, g => (l.results r).isNone && waitingTree p l g && waitingTree p r g

private theorem waitingTree_step (p : Image Op Cut) (s : State) (g : Store)
    (idle : waitingTree p s g = true) (t : Turn Event) (io : t.env.1.2 = true) :
    step rt p t s g = some (s,g) := by
  induction s generalizing t with
  | active f pc x =>
    have ran := FifoProgress.waiting_forever (p:=p) (s:=.active f pc x) (g:=g) idle [t]
      (by intro u mem; simp at mem; simpa [mem] using io)
    cases h : step rt p t (.active f pc x) g with
    | none => simp [run,h] at ran
    | some pair => rcases pair with ⟨s',g'⟩; simpa [run,h] using ran
  | returned => rfl
  | calling f yes no k frame c ih =>
    obtain ⟨unfinished,held⟩ := Bool.and_eq_true_iff.mp idle
    have pending : c.result? = none := by simpa using unfinished
    simp [step,pending,ih held t io]
  | joining f yes no k l r il ir =>
    obtain ⟨both,right⟩ := Bool.and_eq_true_iff.mp idle
    obtain ⟨unfinished,left⟩ := Bool.and_eq_true_iff.mp both
    have pending : l.results r = none := by simpa using unfinished
    have hl := il left {t with path := t.path.tail} io
    have hr := ir right {t with path := t.path.tail} io
    cases side : (t.path.head? == some false) <;> simp [step,pending,side,hl,hr]

def parked (p : Image Op Cut) (c : Config) : Bool :=
  c.1.result?.isNone && waitingTree p c.1 c.2

theorem parked_forever {p : Image Op Cut} {c : Config}
    (stuck : parked p c = true) (ts : List (Turn Event)) (io : ∀ t ∈ ts, t.env.1.2 = true) :
    run rt p c.1 c.2 ts = some c := by
  have idle := (Bool.and_eq_true_iff.mp stuck).2
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    exact run_cons_of (waitingTree_step p c.1 c.2 idle t (io t List.mem_cons_self))
      (ih (fun v mem => io v (List.mem_cons_of_mem _ mem)))

/-- Polling the same blocked leaf can consume arbitrarily many scheduler
    turns even while a different leaf is ready. -/
theorem repeat_poll {p : Image Op Cut} {c : Config} {t : Turn Event}
    (idle : tick p c t = some c) (n : Nat) :
    run rt p c.1 c.2 (List.replicate n t) = some c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ] using run_cons_of idle ih

/-- Count genuine changes in a real schedule, allowing any number of polls
    that leave the exact machine and shared store unchanged. -/
def countRun (p : Image Op Cut) (c : Config) : List (Turn Event) → Option (Config × Nat)
  | [] => some (c,0)
  | t::rest => do
    let d ← tick p c t
    let (z,k) ← countRun p d rest
    return (z,if c = d then k else k+1)

theorem countRun_agrees (p : Image Op Cut) (c : Config) (ts : List (Turn Event)) :
    (countRun p c ts).map Prod.fst = run rt p c.1 c.2 ts := by
  induction ts generalizing c with
  | nil => rfl
  | cons t rest ih =>
    cases st : tick p c t with
    | none => simp [countRun,run,tick] at st ⊢; simp [st]
    | some d =>
      change _ = (tick p c t >>= fun y => run rt p y.1 y.2 rest)
      rw [st]
      change _ = run rt p d.1 d.2 rest
      rw [← ih d]
      cases tail : countRun p d rest with
      | none => simp [countRun,st,tail]
      | some pair => rcases pair with ⟨z,k⟩; simp [countRun,st,tail]

theorem residual_budget {p : Image Op Cut} (sup : supported p = true) {c z : Config} {n k : Nat}
    (cert : live p n c = true) {ts : List (Turn Event)} (hr : countRun p c ts = some (z,k)) :
    ∃ left, live p left z = true ∧ k+left ≤ n := by
  induction ts generalizing c n k with
  | nil => simp [countRun] at hr; obtain ⟨rfl,rfl⟩ := hr; exact ⟨n,cert,by omega⟩
  | cons t rest ih =>
    cases st : tick p c t with
    | none => simp [countRun,st] at hr
    | some d =>
      cases tail : countRun p d rest with
      | none => simp [countRun,st,tail] at hr
      | some pair =>
        rcases pair with ⟨z',k'⟩
        simp [countRun,st,tail] at hr
        obtain ⟨rfl,rfl⟩ := hr
        by_cases same : c = d
        · subst d; simpa using ih cert tail
        · have unfinished : c.1.result? = none := by
            cases done_ : c.1.result? with
            | none => rfl
            | some value =>
              have did := finished_step (p:=p) (c:=c) (by simp [done_]) t
              exact False.elim (same (Option.some.inj (did.symm.trans st)))
          cases n with
          | zero => simp [live,unfinished] at cert
          | succ n =>
            obtain ⟨d',did,choice⟩ := next sup cert unfinished t
            have eq := Option.some.inj (did.symm.trans st)
            subst d'
            obtain eq | advance := choice
            · exact False.elim (same eq.symm)
            · obtain ⟨left,cert',le⟩ := ih advance tail
              exact ⟨left,cert',by simp only [same,↓reduceIte]; omega⟩

/-- After spending the budget on changes, the group has already returned,
    even if the scheduler interleaved arbitrarily many idle polls. -/
theorem changes_finish {p : Image Op Cut} (sup : supported p = true) {c z : Config} {n k : Nat}
    (cert : live p n c = true) {ts : List (Turn Event)} (hr : countRun p c ts = some (z,k))
    (spent : n ≤ k) : z.1.result?.isSome = true := by
  obtain ⟨left,hl,le⟩ := residual_budget sup cert hr
  have zero : left = 0 := by omega
  subst left
  exact hl


private def moves (p : Image Op Cut) (c : Config) : List (Turn Event) → List (Turn Event × Config)
  | [] => []
  | t :: ts =>
    let rest := moves p c ts
    match tick p c t with
    | none => rest
    | some d => if d = c ∨ rest.any (fun pair => decide (pair.2 = d)) then rest else (t,d)::rest

private theorem move_actual {p : Image Op Cut} {c d : Config} {t : Turn Event} (ts : List (Turn Event))
    (mem : (t,d) ∈ moves p c ts) : tick p c t = some d := by
  induction ts with
  | nil => simp [moves] at mem
  | cons u us ih =>
    cases hu : tick p c u with
    | none => exact ih (by simpa [moves,hu] using mem)
    | some d' =>
      by_cases skip : d' = c ∨ (moves p c us).any (fun pair => decide (pair.2 = d')) = true
      · exact ih (by simpa only [moves,hu,if_pos skip] using mem)
      · simp only [moves,hu,skip,↓reduceIte,List.mem_cons] at mem
        rcases mem with same | old
        · cases same; exact hu
        · exact ih old

private structure Node where
  state : Config
  history : List (Turn Event)

private def uniqueNodes : List Node → List Node
  | [] => []
  | n::ns => let rest := uniqueNodes ns
             if rest.any (fun m => decide (m.state = n.state)) then rest else n::rest

private theorem node_was_present (ns : List Node) (n : Node) (mem : n ∈ uniqueNodes ns) : n ∈ ns := by
  induction ns with
  | nil => simp [uniqueNodes] at mem
  | cons head rest ih =>
    by_cases found : (uniqueNodes rest).any (fun m => decide (m.state = head.state)) = true
    · exact List.mem_cons_of_mem _ (ih (by simpa only [uniqueNodes,if_pos found] using mem))
    · simp only [uniqueNodes,if_neg found,List.mem_cons] at mem
      exact mem.elim (fun eq => eq ▸ List.mem_cons_self) (fun m => List.mem_cons_of_mem _ (ih m))

private def expand (p : Image Op Cut) (ns : List Node) : List Node :=
  uniqueNodes (ns.flatMap fun n => (moves p n.state (turns n.state.1)).map fun (t,d) =>
    ⟨d,n.history ++ [t]⟩)

private theorem run_snoc {p : Image Op Cut} {c d z : Config} {ts : List (Turn Event)} {t : Turn Event}
    (ran : run rt p c.1 c.2 ts = some d) (did : tick p d t = some z) :
    run rt p c.1 c.2 (ts ++ [t]) = some z := by
  induction ts generalizing c with
  | nil => simp [run] at ran; subst d; exact run_cons_of did rfl
  | cons u rest ih =>
    cases st : tick p c u with
    | none => simp [run,tick] at st ran; simp [st] at ran
    | some next =>
      change (tick p c u >>= fun y => run rt p y.1 y.2 rest) = some d at ran
      have tail : run rt p next.1 next.2 rest = some d := by simpa [st] using ran
      exact run_cons_of st (ih tail)

private theorem expanded_reachable {p : Image Op Cut} {c : Config} {ns : List Node}
    (old : ∀ n ∈ ns, run rt p c.1 c.2 n.history = some n.state) :
    ∀ n ∈ expand p ns, run rt p c.1 c.2 n.history = some n.state := by
  intro n hn
  obtain ⟨parent,hp,hm⟩ := List.mem_flatMap.mp (node_was_present _ _ hn)
  obtain ⟨⟨t,d⟩,mem,eq⟩ := List.mem_map.mp hm
  subst n
  exact run_snoc (old _ hp) (move_actual _ mem)

private def hunt (p : Image Op Cut) : Nat → List Node → Option Node
  | n, ns =>
    match ns.find? (fun w => parked p w.state) with
    | some result => some result
    | none => match n with
      | 0 => none
      | n+1 => if ns.isEmpty then none else hunt p n (expand p ns)

private theorem hunt_sound {p : Image Op Cut} {c : Config} {ns : List Node} {n : Nat} {w : Node}
    (old : ∀ v ∈ ns, run rt p c.1 c.2 v.history = some v.state)
    (found : hunt p n ns = some w) :
    run rt p c.1 c.2 w.history = some w.state ∧ parked p w.state = true := by
  induction n generalizing ns with
  | zero =>
    cases chosen : ns.find? (fun v => parked p v.state) with
    | none => simp [hunt,chosen] at found
    | some v =>
      simp [hunt,chosen] at found; subst w
      exact ⟨old _ (List.mem_of_find?_eq_some chosen),List.find?_some (p:=fun v : Node => parked p v.state) chosen⟩
  | succ n ih =>
    cases chosen : ns.find? (fun v => parked p v.state) with
    | some v =>
      simp [hunt,chosen] at found; subst w
      exact ⟨old _ (List.mem_of_find?_eq_some chosen),List.find?_some (p:=fun v : Node => parked p v.state) chosen⟩
    | none =>
      cases empty : ns.isEmpty with
      | true => simp [hunt,chosen,empty] at found
      | false => exact ih (expanded_reachable old) (by simpa [hunt,chosen,empty] using found)

def findPark (p : Image Op Cut) (n : Nat) (c : Config) : Option (List (Turn Event)) :=
  (hunt p n [⟨c,[]⟩]).map (·.history)

theorem findPark_sound {p : Image Op Cut} {c : Config} {n : Nat} {ts : List (Turn Event)}
    (found : findPark p n c = some ts) :
    ∃ d, run rt p c.1 c.2 ts = some d ∧ parked p d = true := by
  cases h : hunt p n [⟨c,[]⟩] with
  | none => simp [findPark,h] at found
  | some node =>
    simp [findPark,h] at found; subst ts
    have start (v : Node) (mem : v ∈ [⟨c,[]⟩]) : run rt p c.1 c.2 v.history = some v.state := by
      simp at mem; subst v; rfl
    exact ⟨node.state,hunt_sound start h⟩

inductive Verdict where
  | admitted
  | stranded (trace : List (Turn Event))
  | inconclusive

def initial {p : Vive.Model.Scheduler.Checked} (e : Vive.Model.Scheduler.Executable p) (id : Nat) : Config :=
  (.active e.mainId 0 (e.initial id),e.shared)

/-- Admit only the modeled group. An unsupported or unproved program stays
    inconclusive unless an actual stranded trace is found in the supported image. -/
def check (p : Vive.Model.Scheduler.Checked) (e : Vive.Model.Scheduler.Executable p) (n : Nat) : Verdict :=
  if e.grants.transaction || !supported p.image then .inconclusive else
    let c := initial e 0
    if wave p.image n [c] then .admitted else
      match findPark p.image n c with
      | some ts => .stranded ts
      | none => .inconclusive

theorem admitted_facts {p : Vive.Model.Scheduler.Checked} {e : Vive.Model.Scheduler.Executable p} {n : Nat}
    (h : check p e n = .admitted) (id : Nat) :
    supported p.image = true ∧ live p.image n (initial e id) = true := by
  cases txn : e.grants.transaction with
  | true => simp [check,txn] at h
  | false =>
    cases sup : supported p.image with
    | false => simp [check,txn,sup] at h
    | true =>
      cases cert : live p.image n (initial e 0) with
      | false =>
        cases find : findPark p.image n (initial e 0) <;> simp [check,txn,sup,cert,find] at h
      | true =>
        have ids : e.initial id = e.initial 0 := FifoProgress.initial_irrelevant e.grants txn id 0
        exact ⟨rfl,by simpa only [initial,ids] using cert⟩

/-- At every real reachable unfinished group state there is a reliable changing
    scheduler turn for either host branch and allocation response. -/
theorem checked_progress {p : Vive.Model.Scheduler.Checked} {e : Vive.Model.Scheduler.Executable p} {n : Nat}
    (h : check p e n = .admitted) (id : Nat) (ts : List (Turn Event)) :
    ∃ d, run rt p.image (initial e id).1 (initial e id).2 ts = some d ∧
    (d.1.result? = none → ∀ branch alloc, ∃ path d',
      tick p.image d (sample path branch alloc true) = some d' ∧ d' ≠ d) := by
  obtain ⟨sup,cert⟩ := admitted_facts h id
  exact no_stranded_prefix sup cert ts

theorem checked_changes {p : Vive.Model.Scheduler.Checked} {e : Vive.Model.Scheduler.Executable p} {n k : Nat} {z : Config}
    (h : check p e n = .admitted) (id : Nat) (ts : List (Turn Event))
    (ran : countRun p.image (initial e id) ts = some (z,k)) (spent : n ≤ k) :
    z.1.result?.isSome = true := by
  obtain ⟨sup,cert⟩ := admitted_facts h id
  exact changes_finish sup cert ran spent

/-- Each reported counterexample reaches a genuinely unfinished parked FIFO
    group, with the exact machine and store fixed on every reliable suffix. -/
theorem checked_stranded {p : Vive.Model.Scheduler.Checked} {e : Vive.Model.Scheduler.Executable p} {n : Nat} {ts : List (Turn Event)}
    (found : check p e n = .stranded ts) (id : Nat) :
    ∃ d, run rt p.image (initial e id).1 (initial e id).2 ts = some d ∧ d.1.result? = none ∧
      ∀ suffix : List (Turn Event), (∀ t ∈ suffix, t.env.1.2 = true) →
        run rt p.image d.1 d.2 suffix = some d := by
  cases txn : e.grants.transaction with
  | true => simp [check,txn] at found
  | false =>
    cases sup : supported p.image with
    | false => simp [check,txn,sup] at found
    | true =>
      cases cert : live p.image n (initial e 0) with
      | true => simp [check,txn,sup,cert] at found
      | false =>
        cases find : findPark p.image n (initial e 0) with
        | none => simp [check,txn,sup,cert,find] at found
        | some path =>
          simp [check,txn,sup,cert,find] at found
          subst ts
          obtain ⟨d,r,stuck⟩ := findPark_sound find
          refine ⟨d,?_,?_,parked_forever stuck⟩
          · have ids : e.initial id = e.initial 0 := FifoProgress.initial_irrelevant e.grants txn id 0
            simpa only [initial,ids] using r
          · simpa using (Bool.and_eq_true_iff.mp stuck).1

end FifoGroup

#print axioms FifoGroup.normalized_step
#print axioms FifoGroup.wave_exact
#print axioms FifoGroup.ready_worker
#print axioms FifoGroup.reachable_cert
#print axioms FifoGroup.no_stranded_prefix
#print axioms FifoGroup.parked_forever
#print axioms FifoGroup.findPark_sound
#print axioms FifoGroup.countRun_agrees
#print axioms FifoGroup.changes_finish
#print axioms FifoGroup.checked_progress
#print axioms FifoGroup.checked_changes
#print axioms FifoGroup.checked_stranded

