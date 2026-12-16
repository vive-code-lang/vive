-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ScalarInputs.Requests
import ViveProofs.Inputs.Scalar.Reach
import ViveProofs.Packages.Loans.Calls
import ViveProofs.Packages.Loans.Layouts

/-! Direct shared loans and substitutions along finite paths of written calls. -/
namespace ViveProofs.Packages.Loans
open Vive.Core Storage

private theorem loan {α} (f : Nat → Nat → Option α)
    (hit : StorageInputs.withLoan? (fun d i => some (d,i)) op = some (dst,src)) :
    StorageInputs.withLoan? f op = f dst src := by
  unfold StorageInputs.withLoan? at *
  split at hit <;> cases hit <;> rfl

/-- A shared loan of a live formal, at any concrete or generic type. -/
def Shared (q : CheckedProc) (i : Nat) (ty : Ty) :=
  ∃ src dst target op yes no,
    q.decl.args[i]? = some src ∧ src.live ∧ src.ty.owns ∧
    q.decl.slots[dst]? = some target ∧ (target.ty = .ref ty ∨ target.ty = .slice ty) ∧
    .step op yes no ∈ q.code.toList ∧
    StorageInputs.withLoan? (fun d j => some (d,j)) op = some (dst,i)

/-- A shared, type-dependent loan of a live input. -/
def Borrows (q : CheckedProc) (i : Nat) (ty : Ty) :=
  !q.decl.params.isEmpty ∧ !TypeGrowth.isGround ty ∧ Shared q i ty

private theorem active {p : Checked} (member : q ∈ p.procs) (b : Borrows q i ty) :
    p.arenaReads?.isSome := by
  obtain ⟨generic,variable_,src,dst,target,op,x,y,input,live,owns,slot,kind,_⟩ := b
  let test := fun (s : Slot) => match s.ty with
    | .ref t | .slice t => !TypeGrowth.isGround t
    | _ => false
  let candidate := fun (d : Proc) =>
    !d.params.isEmpty && (d.locals.any test || d.args.any test) && d.args.any (fun s => s.live && s.ty.owns)
  have grant : test target := by
    rcases kind with h | h <;> simpa [test,h] using variable_
  have any : q.decl.slots.any test := List.any_eq_true.mpr ⟨target,List.mem_of_getElem? slot,grant⟩
  have source : q.decl.args.any (fun s => s.live && s.ty.owns) :=
    List.any_eq_true.mpr ⟨src,List.mem_of_getElem? input,by simp [live,owns]⟩
  have active : candidate q.decl := by
    simp only [Proc.slots,List.any_append] at any
    simp [candidate,generic,source,Bool.or_comm,any]
  have active : p.procs.any (candidate ·.decl) := List.any_eq_true.mpr ⟨q,member,active⟩
  change (if p.procs.any (candidate ·.decl) then some (StorageInputs.Arenas.ofChecked p) else none).isSome
  simp [active]

private theorem slotAt (slots : List Slot) {i : Nat} {s : Slot} (slot : slots[i]? = some s) :
    slots.toArray[i]! = s := by
  obtain ⟨h,e⟩ := List.getElem?_eq_some_iff.mp slot
  rw [getElem!_pos _ _ (by simpa using h)]
  simpa using e

private def changes (g : StorageInputs.LoanTypes) (dst src : Nat) :=
  let (slots,a) := g.get
  let writable := match slots[dst]!.ty with
    | .ref t | .slice t => a.contains t
    | t => t.isExclusiveView
  (if writable then some src else none).toList

private theorem writes (g : StorageInputs.LoanTypes)
    (loan : StorageInputs.withLoan? (fun d i => some (d,i)) op = some (dst,src)) :
    StorageInputs.writes g (.step op y n) = match g.members with
      | none => dst :: changes g dst src
      | some s => (dst :: changes g dst src) ++ (dst :: changes g dst src).filterMap s.member? := by
  unfold StorageInputs.withLoan? at loan
  split at loan <;> cases loan
  all_goals try rfl

  rename_i series
  cases series <;> rfl

private theorem localWrites (ctx : ScalarInputs.Forwarding p) (g : StorageInputs.LoanTypes) (ins : Instr) :
    StorageInputs.writes g ins ⊆ StorageInputs.uses ctx g ins := by
  unfold StorageInputs.uses
  split
  · simp only [StorageInputs.writes]
    cases g.members <;> simp
  · exact fun _ h => h

private theorem preserved {p : Checked} {q : CheckedProc}
    (found : p.findProc? q.decl.name = some q) (body : !q.decl.isMethod && q.decl.nativeLeaf.isNone)
    (plan : StorageInputs.ReadPlan (.indexed p) q i) (slot : i < q.decl.args.length) (here : ins ∈ q.code) :
    i ∉ StorageInputs.writes (StorageInputs.loans p q.decl) ins := by
  rcases plan with local_ | followed
  · exact fun changed => local_ _ here (localWrites (.indexed p) _ _ changed)
  have pos : Inputs.Scalar.Position p (q.decl.name,i) := ⟨q,found,slot⟩
  have seen := pos.visited
  rw [←Inputs.Scalar.indexed p] at seen
  have hit : (ScalarInputs.Forwarding.indexed p).find? q.decl.name = some q :=
    (p.proceduresByName_eq _).trans found
  exact followed _ _ _ seen hit body _ here

/-- A call from an exposed member of a verified read passes the
    forwarded-position check even if its receiver declares a read. -/
theorem retained {p : Checked} {q : CheckedProc}
    (found : p.findProc? q.decl.name = some q) (body : !q.decl.isMethod && q.decl.nativeLeaf.isNone)
    (plan : StorageInputs.ReadPlan (.indexed p) q i) (slot : i < q.decl.args.length)
    (members : (StorageInputs.loans p q.decl).members = some s)
    (here : .step (.call name types args windows) y n ∈ q.code)
    (actual : args[j]? = some a) (field : s.member? a = some i) : s.retains name j := by
  have no := preserved found body plan slot here
  cases changed : s.retains name j <;> try rfl
  exact False.elim <| no (by
    simp only [StorageInputs.writes,members,Option.elim,StorageInputs.Scoped.forwarded]
    apply List.mem_filterMap.mpr
    exact ⟨(a,j),List.mk_mem_zipIdx_iff_getElem?.mpr actual,by simp [field,changed,guard]⟩)

/-- Successful review of an ordinary body excludes writable destination
    storage from direct loans at the reviewed type. -/
theorem Shared.safe {p : Checked} {q : CheckedProc} (layouts : Records.Valid p.records)
    (found : p.findProc? q.decl.name = some q) (body : !q.decl.isMethod && q.decl.nativeLeaf.isNone)
    (plan : StorageInputs.ReadPlan (.indexed p) q i) (shared : Shared q i ty) :
    Storage.ArenaFree p.records ty := by
  obtain ⟨src,dst,target,op,y,n,input,_,_,slot,kind,member,loan⟩ := shared
  let g := StorageInputs.loans p q.decl
  have here : IR.Instruction.step op y n ∈ q.code := Array.mem_toList.mp member
  have no : i ∉ StorageInputs.writes g (.step op y n) :=
    preserved found body plan (List.getElem?_eq_some_iff.mp input).1 here
  rw [writes g loan] at no
  have kept : i ∉ dst :: changes g dst i := by
    intro present
    apply no
    cases g.members with
    | none => exact present
    | some _ => exact List.mem_append_left _ present
  apply (Storage.forLoans_iff layouts ty).mp
  apply Bool.eq_false_iff.mpr
  intro yes
  have atDst := slotAt _ slot
  rcases kind with kind | kind
  all_goals simp [g,StorageInputs.LoanTypes.get,StorageInputs.loans,deferredIndex,Thunk.get,changes,atDst,kind,yes] at kept

theorem seed (b : Borrows q i ty) (exposed : k ∈ StorageInputs.exposed layouts q.decl ty) :
    ((q.decl.name,some i),k) ∈ StorageInputs.openLoans layouts q := by
  obtain ⟨generic,variable_,src,dst,target,op,x,y,input,live,owns,slot,kind,member,borrowed⟩ := b
  have h : i < q.decl.args.length := (List.getElem?_eq_some_iff.mp input).1
  have atSrc : q.decl.slots.toArray[i]! = src := slotAt _ (by simpa [Proc.slots,List.getElem?_append_left h] using input)
  have atDst := slotAt _ slot
  rw [StorageInputs.openLoans,if_neg (by simpa using generic)]
  refine List.mem_flatMap.mpr ⟨.step op x y,member,?_⟩
  change _ ∈ (StorageInputs.withLoan? _ op).getD []
  rw [loan _ borrowed]
  have vars (types : List Ty) := congrFun (TypeQuery.memo types id
    (fun _ => true) (StorageInputs.exposed layouts q.decl)).property ty
  rcases kind with ref | slice
  all_goals
    simp [*,deferredIndex,Thunk.get,guard]

theorem inferredFree {p : Checked} (inP : q ∈ p.procs) (loan : Borrows q i ty)
    (well : Substitution p.records q.decl args ty) (ok : Holds p args (q.decl.name,some i)) :
    ArenaFree p.records (ty.subst (q.decl.params.zip args)) := by
  apply well.exact.mp
  intro k hit
  apply ok
  apply (inferred p (fun _ => false)).mpr
  refine .root ?_
  rw [seeds,if_pos (active inP loan)]
  exact List.mem_flatMap.mpr ⟨q,inP,seed loan hit⟩

theorem published_holds {p : Checked} (granted : g ∈ StorageInputs.permissions ({} : StorageInputs.Reader p) q)
    (opts : ∀ i ∈ g.withoutDestinations, ∀ t, args[i]? = some t → ArenaFree p.records t) :
    Holds p args (q.decl.name,some g.position) := by
  intro k hk
  obtain ⟨i,hi,rfl⟩ := (published granted).mp hk
  exact opts i hi

/-- Follow calls and declared callbacks on their substituted arguments.
    At a declared read a mandatory condition applies to the input. -/
inductive Path (p : Checked) (root : Key) (actual : List Ty) : Key → List Ty → Prop where
  | start : Path p root actual root actual
  | read (entry : Path p root actual (q.decl.name,none) args) (member : q ∈ p.procs)
      (declared : i ∈ q.decl.requiredReadOnly) : Path p root actual (q.decl.name,some i) args
  | call (entry : Path p root actual (q.decl.name,i) args) (member : q ∈ p.procs)
      (sent : Forwards q i dest ts)
      (types : ∀ ty ∈ ts, Substitution p.records q.decl args ty) :
      Path p root actual dest (ts.map (·.subst (q.decl.params.zip args)))

theorem Path.holds (path : Path p root actual key args) (ok : Holds p actual root) :
    Holds p args key := by
  induction path with
  | start => exact ok
  | read _ q read ih => exact requires q read ih
  | call _ q written ts ih => exact follows q written ts ih

theorem mandatory_holds {p : Checked} {q : CheckedProc} (generic : !q.decl.params.isEmpty)
    (required : Satisfies p.records args (StorageInputs.requirements q ({} : StorageInputs.Reader p).loans)) :
    Holds p args (q.decl.name,none) := by
  unfold StorageInputs.requirements at required
  rw [if_neg (by simpa using generic)] at required
  exact required

/-- Any reached shared loan has no destination arena after substitution.
    Both compiler queries agree, including when the type missed the cache. -/
theorem Path.safe {p : Checked} {q : CheckedProc} (path : Path p root actual (q.decl.name,some i) args)
    (ok : Holds p actual root) (inP : q ∈ p.procs) (loan : Borrows q i ty)
    (well : Substitution p.records q.decl args ty) :
    let t := ty.subst (q.decl.params.zip args)
    ArenaFree p.records t ∧ (StorageInputs.Arenas.ofChecked p).contains t = false ∧
      (StorageInputs.Arenas.forLoans p).contains t = false := by
  have free := inferredFree inP loan well (path.holds ok)
  exact ⟨free,checkedFree free,declaredFree free⟩

end ViveProofs.Packages.Loans
