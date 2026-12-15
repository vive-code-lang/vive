-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
import Vive.Core.Optimize.Calls.Facts
import Vive.Core.Reference.BankLifetime.Direct
import Vive.Compiler.Correspondence.Scheduling.Plan
import Vive.Compiler.Correspondence.Homes
import Vive.Compiler.Optimization.Banks.StackFlow
import Vive.Compiler.Optimization.Observations

/-! Follow the control-flow edges of the prepared graph. A mask records
the bank positions that may have saved words. At a removed restore the original
machine must take its empty edge. At a fused save the next source
instruction must pop exactly that bank into the target destination. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Correspondence

def passive (op : Op) := BankLifetime.ordinary op || (BankLifetime.destinations op).isSome

def scalar : Op → Bool
  | .drop _ => true
  | op => passive op

theorem directScalar (ok : scalar op) : directRoute env (.step op y n) := by
  cases op <;> first | rfl | contradiction

def ordinaryInstruction : Instr → Bool
  | .jump _ => true
  | .step op .. => scalar op
  | _ => false

def knowledge (env : Methods) (b : CheckedProc) := observedAt [] b [] (env.worker b.decl.name).seed

def revised (facts : Optimization.Point) (i j : Instr) :=
  ordinaryInstruction j && (checkPlaces [] (fun _ => []) facts i j).isSome

abbrev aliases := Frame.Homes.known

def Kept (facts : Frame.Homes.Facts) (k : Nat) (x : Arg) (next : Nat) (out : Instr) : Prop :=
  match out with
  | .step (.bank (.save bank y)) yes _ => bank = k ∧ Frame.Homes.sameWord facts x y = true ∧ yes = next
  | _ => False

-- Expand both save tests at the call site. Equal operands need no alias table.
@[macro_inline] instance : Decidable (Kept facts k x n out) := by
  unfold Kept Frame.Homes.sameWord
  split <;> infer_instance

def chooseLiteral (facts : Frame.Homes.Facts) (f : Cmp) (x y : Arg) (ok no : Nat) :=
  match Frame.Homes.original facts x,Frame.Homes.original facts y with
  | .lit a,.lit b => some (if f.eval a b then ok else no)
  | _,_ => none

def Pair (a : CheckedProc) (facts : Frame.Homes.Facts) (k : Nat) (x : Arg) (next : Nat) (out : Instr) : Prop :=
  match out with
  | .step (.set dst' x') to_ _ =>
    match a.code[next]? with
    | some (.step (.bank (.restore dst bank)) yes _) =>
      bank = k ∧ dst' = dst ∧ yes = to_ ∧ dst < a.decl.slots.length ∧ Frame.Homes.sameWord facts x x'
    | _ => False
  | _ => False

@[macro_inline] instance : Decidable (Pair a facts k x n out) := by
  unfold Pair Frame.Homes.sameWord
  split
  · split <;> infer_instance
  · infer_instance

def Allocation (facts : Frame.Homes.Facts) (d : Nat) (count : Arg) (y n : Nat) : Instr → Prop
  | .step (.alloc k size) yes no => k = d ∧ yes = y ∧ no = n ∧ Frame.Homes.sameWord facts count size
  | _ => False

@[macro_inline] instance : Decidable (Allocation facts d count y n after) := by
  unfold Allocation Frame.Homes.sameWord
  split <;> infer_instance

def Rule (env : Methods) (a b : CheckedProc) (pc : Nat) (full : Mask) (before after : Instr) : Prop :=
  match before with
  | .ret _ | .jump _ => before = after
  | .step op yes no =>
    match op with
    | .choice | .fromWords .. | .move .. => before = after
    | .alloc d size => Allocation (aliases b pc) d size yes no after
    | .reserve d _ => before = after ∧ (a.decl.slots[d]!.ty == Ty.owner) ∧ (b.decl.slots[d]!.ty == Ty.owner)
    | .bank (.copy d _ src ..) => before = after ∧ d < a.decl.slots.length ∧ src < a.decl.slots.length
    | .bank .cleanup => before = after ∧ ValueInputs.bankLayout a.decl = ValueInputs.bankLayout b.decl
    | .bank (.save k x) =>
      k < a.decl.slots.length ∧ ((env.fixed = false ∧ Pair a (aliases b pc) k x yes after) ∨ Kept (aliases b pc) k x yes after)
    | .bank (.restore d k) =>
      d < a.decl.slots.length ∧ k < a.decl.slots.length ∧ ((k ∉ full ∧ after = .jump no) ∨ before = after)
    | .protocol p => (Op.canTakeFailure (.protocol p) = true ∨ yes = no) ∧ before = after
    | .cmp f x y => before = after ∨ (chooseLiteral (aliases b pc) f x y yes no).map IR.Instruction.jump = some after ∨ revised (knowledge env b pc) before after
    | _ => scalar op = true ∧ (before = after ∨ revised (knowledge env b pc) before after)
  | _ => False

private def checkRule (read : Frame.Homes.Reader b) : Decidable (Rule env a b pc full i j) := by
  unfold Rule aliases
  rw [←read.property]
  split <;> try infer_instance
  split <;> infer_instance

instance : Decidable (Rule env a b pc full i j) := checkRule (Frame.Homes.reader b)

structure Scope where
  methods : Methods
  inner : Bool

def Post (scope : Scope) (b : CheckedProc) (full : Mask) (i : Instr) :=
  scope.inner = true → ∀ ok, i = .ret ok → Covers (scope.methods.bound b) full ∧ scope.methods.mayReturn b.decl.name ok

instance : Decidable (Post scope b full i) := by
  unfold Post Covers
  cases scope.inner <;> cases i <;> simp <;> infer_instance

/-- A dirty position crosses a call in either direction only if the
receiving position was included in the corresponding mark set. -/
abbrev Inward (args : List Nat) (full inner : Mask) := ∀ x ∈ args.zipIdx, x.1 ∈ full → x.2 ∈ inner
abbrev Outward (args : List Nat) (inner full : Mask) := ∀ x ∈ args.zipIdx, x.2 ∈ inner → x.1 ∈ full

abbrev Binding (env : Methods) (q : CheckedProc) (pc : Nat) (full : Mask) (n : String) (xs : List Nat) :=
  (n,xs.length) ∈ env.signatures ∧ Inward xs full (env.mark n) ∧ Outward xs (env.mark n) (env.bound q) ∧
    ((env.worker n).check (knowledge env q pc) xs []).isSome = true

theorem Binding.narrow (h : Binding env q pc full n xs) (inc : Covers full old) : Binding env q pc old n xs :=
  ⟨h.1,fun x hx hit => h.2.1 x hx (inc _ hit),h.2.2⟩

def Invocation (scope : Scope) (a b : CheckedProc) (pc : Nat) (full : Mask) (i j : Instr) : Prop :=
  match j with
  | .step (.call n ts xs []) y z =>
    i = .step (.call (scope.methods.worker n).source ts xs []) y z ∧ Binding scope.methods b pc full n xs ∧
    (Scheduling.metadata a pc).grantCut = (Scheduling.metadata b pc).grantCut ∧
    (Scheduling.metadata a pc).tailCall = (Scheduling.metadata b pc).tailCall
  | _ => False

instance : Decidable (Invocation scope a b pc full i j) := by unfold Invocation; split <;> infer_instance

deriving instance DecidableEq for Parallel.Site

abbrev Arms (env : Methods) (b : CheckedProc) (pc : Nat) (full : Mask) (s : Parallel.Site) :=
  Binding env b pc full s.left.name s.left.slots ∧ Binding env b pc full s.right.name s.right.slots

abbrev Landing (env : Methods) (src dst : Parallel.Site) :=
  ∀ left right, env.mayReturn dst.left.name left → env.mayReturn dst.right.name right →
    src.continuation left right = dst.continuation left right

abbrev Named (env : Methods) (a b : Parallel.Arm) :=
  a.name = (env.worker b.name).source ∧ a.slots = b.slots

abbrev Siblings (env : Methods) (src dst : Parallel.Site) :=
  Named env src.left dst.left ∧ Named env src.right dst.right ∧ Landing env src dst

def Fork (env : Methods) (a b : CheckedProc) (pc : Nat) (full : Mask) (i j : Instr) : Prop :=
  match i with
  | .step .joinStart .. =>
    match Parallel.site a pc, Parallel.site b pc with
    | .ok s,.ok t => env.fixed = true ∧ i = j ∧ Siblings env s t ∧
        (Scheduling.metadata a pc).totalFork = (Scheduling.metadata b pc).totalFork ∧
        (Scheduling.metadata a s.gate).grantCut = (Scheduling.metadata b t.gate).grantCut ∧
        Arms env b pc full t
    | _,_ => False
  | _ => False

instance : Decidable (Fork env a b pc full i j) := by
  unfold Fork
  split
  · split <;> infer_instance
  · infer_instance

abbrev Point (scope : Scope) (a b : CheckedProc) (pc : Nat) (full : Mask) (i j : Instr) :=
  (Rule scope.methods a b pc full i j ∨ Invocation scope a b pc full i j ∨ Fork scope.methods a b pc full i j) ∧ Post scope b full j

private def acceptsWith (scope : Scope) (a b : CheckedProc) (read : Frame.Homes.Reader b) (pc : Nat) (full : Mask) :=
  match a.code[pc]?,b.code[pc]? with
  | some i,some j =>
    letI : Decidable (Rule scope.methods a b pc full i j) := checkRule read
    decide (Point scope a b pc full i j)
  | _,_ => false

def accepts (scope : Scope) (a b : CheckedProc) :=
  acceptsWith scope a b (Frame.Homes.reader b)

theorem accepted (ok : accepts scope a b pc full) :
    ∃ i j, a.code[pc]? = some i ∧ b.code[pc]? = some j ∧ Point scope a b pc full i j := by
  unfold accepts acceptsWith at ok
  split at ok
  · rename_i i j x y
    exact ⟨i,j,x,y,of_decide_eq_true ok⟩
  · contradiction

structure Body (a b : CheckedProc) (scope : Scope) : Prop where
  layout : Link.SameFrame a.decl b.decl
  all : ∀ pc full, Visits scope.methods b pc full → accepts scope a b pc full = true

def Allowed (env : Methods) (b : CheckedProc) (name : String) :=
  ∀ {ok pc full}, Visits env b pc full → b.code[pc]? = some (.ret ok) → env.mayReturn name ok

theorem Body.allowed (body : Body a b ⟨env,true⟩) : Allowed env b b.decl.name := by
  intro _ _ _ seen site
  obtain ⟨_,_,_,here,_,post⟩ := accepted (body.all _ _ seen)
  exact (post rfl _ (Option.some.inj (here.symm.trans site))).2

private theorem Rule.narrow (ok : Rule env a b pc full i j) (h : Covers full held) : Rule env a b pc held i j := by
  unfold Rule at ok ⊢
  split at ok <;> try exact ok
  split at ok <;> try exact ok
  obtain ⟨dst,k,empty|same⟩ := ok
  · exact ⟨dst,k,.inl ⟨fun known => empty.1 (h _ known),empty.2⟩⟩
  · exact ⟨dst,k,.inr same⟩

private theorem Point.narrow (ok : Point scope a b pc full i j) (h : Covers full held) : Point scope a b pc held i j := by
  obtain ⟨step,post⟩ := ok
  refine ⟨?_,fun inner v ret => ⟨fun k mem => (post inner v ret).1 k (h _ mem), (post inner v ret).2⟩⟩
  rcases step with step|call|gate
  · exact .inl (step.narrow h)
  · right; left
    unfold Invocation at call ⊢
    split at call <;> try contradiction
    exact ⟨call.1,call.2.1.narrow h,call.2.2⟩
  · right; right
    unfold Fork at gate ⊢
    split at gate <;> try contradiction
    split at gate <;> try contradiction
    obtain ⟨f,s,t,x,y,l,r⟩ := gate
    exact ⟨f,s,t,x,y,l.narrow h,r.narrow h⟩

private theorem narrower (ok : accepts scope a b pc full) (h : Covers full held) : accepts scope a b pc held := by
  obtain ⟨_,_,l,r,rule⟩ := accepted ok
  simp only [accepts,acceptsWith,l,r,decide_eq_true_eq]
  exact rule.narrow h

def checkBody (a b : CheckedProc) (scope : Scope) : Option (PLift (Body a b scope)) :=
  if layout : Link.SameFrame a.decl b.decl then
    match found : solve scope.methods b with
    | some table =>
      let read := Frame.Homes.reader b
      if points : Certification.Every table (fun pc full => full.all (acceptsWith scope a b read pc)) then
        some ⟨layout,by
          intro pc held seen
          obtain ⟨full,hit,h⟩ := seen.facts found
          exact narrower (points (Option.join_eq_some.mp hit)) h⟩
      else none
    | none => none
  else none

structure Callee (p q : Checked) (methods : Methods) (method : String × Nat) where
  before : CheckedProc
  after : CheckedProc
  source : p.findProc? (methods.worker method.1).source = some before
  target : q.findProc? method.1 = some after
  ordinary : before.decl.nativeLeaf = none ∧ after.decl.nativeLeaf = none
  arity : before.decl.args.length = method.2
  accepted : Body before after ⟨methods,true⟩

private def checkCallee (p q : Checked) (methods : Methods) (method : String × Nat) :
    Option (PLift (Nonempty (Callee p q methods method))) :=
  match left : p.findProc? (methods.worker method.1).source, right : q.findProc? method.1 with
  | some a,some b =>
    if h : (a.decl.nativeLeaf = none ∧ b.decl.nativeLeaf = none) ∧ a.decl.args.length = method.2 then
      (checkBody a b ⟨methods,true⟩).map fun body => ⟨⟨a,b,left,right,h.1,h.2,body.down⟩⟩
    else none
  | _,_ => none

def Linked (p q : Checked) (methods : Methods) := ∀ m ∈ methods.signatures, Nonempty (Callee p q methods m)

structure Certificate (p q : Checked) (name : String) where
  before : CheckedProc
  after : CheckedProc
  source : p.findProc? name = some before
  target : q.findProc? name = some after
  methods : Methods
  vacant : (methods.worker after.decl.name).seed = []
  accepted : Body before after ⟨methods,false⟩
  linked : Linked p q methods

/-- A linked worker's return obligation also suffices at the root.
    A worker specialized from another procedure cannot supply that proof. -/
private theorem Linked.entry (linked : Linked p q methods) (left : p.findProc? name = some a) (right : q.findProc? name = some b)
    (listed : ∃ m ∈ methods.signatures, m.1 = name) (same : (methods.worker name).source = name) :
    Body a b ⟨methods,false⟩ := by
  obtain ⟨m,mem,key⟩ := listed
  obtain ⟨w⟩ := linked m mem
  have x := w.source
  have y := w.target
  rw [key,same,left] at x
  rw [key,right] at y
  have h := w.accepted
  rw [←Option.some.inj x,←Option.some.inj y] at h
  refine ⟨h.layout,fun pc full seen => ?_⟩
  obtain ⟨i,j,l,r,step,_⟩ := accepted (h.all pc full seen)
  simp only [accepts,acceptsWith,l,r,decide_eq_true_eq]
  exact ⟨step,by simp [Post]⟩

private def checkGraph (p q : Checked) (name : String) (methods : Methods) : Option (Certificate p q name) :=
  match left : p.findProc? name, right : q.findProc? name with
  | some a,some b => do
    if empty : (methods.worker b.decl.name).seed = [] then
      let linked : PLift (Linked p q methods) ← Certification.all (checkCallee p q methods) methods.signatures
      let body ← if root : (∃ m ∈ methods.signatures, m.1 = name) ∧ (methods.worker name).source = name then
          some ⟨linked.down.entry left right root.1 root.2⟩
        else checkBody a b ⟨methods,false⟩
      return ⟨a,b,left,right,methods,empty,body.down,linked.down⟩
    none
  | _,_ => none

private def signatures (q : Checked) := q.procs.map fun f => (f.decl.name,f.decl.args.length)

/-- Read the native optimizer's bank-alias closure. The checker
re-establishes the proposed marks at entry, transfer and return. -/
def proposed (q : Checked) (root : String) : Methods :=
  let facts := Optimizer.Calls.analyze q root true
  let masks := facts.masks q
  { signatures := signatures q, mark := fun name => masks.getD name [], fixed := facts.joined,
    mayReturn := fun n => Optimization.allowed facts.silent q n [] }

def inspect (p q : Checked) (name : String) (choices : List Worker := []) : Option (Certificate p q name) :=
  checkGraph p q name {} <|> checkGraph p q name {signatures := signatures q} <|>
    let methods := proposed q name
    checkGraph p q name methods <|>
      if choices.isEmpty then none else
        let workers := Std.HashMap.ofList (choices.map fun w => (w.name,w))
        checkGraph p q name {methods with worker := fun n => workers.getD n (.ordinary n)}

end Vive.Compiler.Optimization.Banks
