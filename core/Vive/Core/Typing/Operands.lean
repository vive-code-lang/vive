-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier.Distinct
import Vive.Core.DeferredIndex
import Vive.Core.Typing.Objects
import Vive.Core.IR.Object.Selection
import Vive.Core.TypeBindings
import Vive.Core.Check.Operands
import Vive.Core.Check.CallTyping.Windows
import Vive.Core.Typing.Type
import Vive.Core.Check.Refusals
import Vive.Core.CallFrame.Model
import Vive.Core.IR.Operands
import Vive.SystemViewCheck

/-! Declarative typing for allocated instructions. Slot numbers, type arguments,
    field paths and branch targets are the ones consumed by Reference and native
    lowering. No rule parses an opcode string or invokes the source resolver. -/
namespace Vive.Core.Typing

attribute [local instance] decideDistinct

/-- Require a particular entry to exist, without comparing whole procedure bodies. -/
def Found (o : Option α) (P : α → Prop) : Prop := ∃ a, o = some a ∧ P a

instance {P : α → Prop} [DecidablePred P] : Decidable (Found o P) :=
  match o with
  | none => isFalse (by simp [Found])
  | some a => decidable_of_iff (P a) (by simp [Found])

structure Env where
  records : List Record
  callee : String → Option Proc
  withoutErr : String → Bool
  caller : Proc
  slots : Array Slot
  plan : CallFrame.Plan

abbrev Env.ofLookup (p : Checked) (plan : CallFrame.Plan)
    (find : String → Option CheckedProc) (d : Proc) : Env :=
  let quiet := fun n => (find n).any (fun q => q.decl.fixedExit q.code)
  ⟨p.records,fun n => (find n).map (·.decl),
    fun n => quiet n && (p.methods.lookup n).all (·.fixedExits quiet),
    d,d.slots.toArray,plan⟩

def env (p : Checked) (d : Proc) (plan : CallFrame.Plan) : Env :=
  Env.ofLookup p plan p.findProc? d

/-- Share a first-match procedure index over a batch of workers. -/
def environments (p : Checked) (plan : CallFrame.Plan) :
    {get : Proc → Env // get = (env p · plan)} :=
  let procs := deferredIndex fun _ => p.proceduresByName
  let find := fun name => procs.get[name]?
  ⟨Env.ofLookup p plan find, by
    have same : find = p.findProc? := funext p.proceduresByName_eq
    rw [same]; rfl⟩

def Env.slot (g : Env) (i : Nat) := g.slots[i]?.getD default
def Env.ty (g : Env) (i : Nat) := (g.slot i).ty
abbrev Env.record (g : Env) := findDecl? g.records Record.name

instance : Decidable (Formed (findDecl? rs Record.name) ps localOK t) :=
  let p : Program := { records := rs, procs := [] }
  match h : Check.validTy p ps localOK t with
  | .ok () => isTrue ((Check.validTy_iff p).mp h)
  | .error _ => isFalse fun ok => by cases h.symm.trans ((Check.validTy_iff p).mpr ok)

def SlotType (rs : List Record) (params : List String) : Ty → Prop
  | .host (.record n) | .host (.slice (.record n)) => Found (findDecl? rs Record.name n) (·.isHostView = true)
  | .host .text | .host (.slice .text) | .span | .bytes | .mutbytes | .packedBytes .. | .slice .bytes => True
  | .ref t | .slice t | .view _ t => Formed (findDecl? rs Record.name) params false t
  | t => Formed (findDecl? rs Record.name) params true t

instance : Decidable (SlotType rs ps t) := by unfold SlotType; split <;> infer_instance

/-- An anchored product can store immutable views. An ordinary field or
    parameter cannot contain a view whose issuing frame may have ended. -/
def FieldType (rs : List Record) (r : Record) (f : Field) : Prop :=
  let paired := r.pairedFields.any fun (a,b) => f.name == a || f.name == b
  let position := r.anchorField.isSome || paired || r.sameRootField rs f
  if r.isHostView then
    (f.ty matches .word | .boolean | .host _) ∧ SlotType rs r.params f.ty
  else if r.anchor.isSome && (f.ty matches .bytes | .ref _ | .slice _) then SlotType rs r.params f.ty
  else Formed (findDecl? rs Record.name) r.params (position || (r.anchor.isSome && !r.cases.isEmpty)) f.ty ∧
    (r.anchor.isSome ∧ !r.cases.isEmpty ∧ (f.ty.scopedRoots? rs).isSome → f.ty.scopeRoot? rs = r.anchor)

instance : Decidable (FieldType rs r f) := by unfold FieldType; infer_instance

def Nominal (rs : List Record) (r : Record) : Prop :=
  r.params.Nodup ∧ (r.fields.map (·.name)).Nodup ∧
  (r.cases.isEmpty ∨ ((r.cases.map Prod.fst).Nodup ∧ (r.cases.map Prod.snd).sum = r.fields.length)) ∧
  ∀ f ∈ r.fields, FieldType rs r f

instance : Decidable (Nominal rs r) := by unfold Nominal; infer_instance

def Env.projectField (g : Env) (t : Ty) (j : Nat) : Option Ty := do
  let .named n args := t | none
  let r ← g.record n
  let f ← (r.fieldsAt args)[j]?
  guard (r.cases.isEmpty && r.canReadFieldAt g.caller.layoutSite f.name)
  return f.ty

/-- Projection follows the actual indices from the outer record inwards. -/
def Env.project (g : Env) (i : Nat) (path : PlacePath) : Option Ty := do
  let base ← g.slots[i]?
  guard (!path.indirect || base.ty matches .ref _)
  let root := if path.indirect then base.ty.referent else base.ty
  path.fieldsRev.reverse.foldlM g.projectField root

def intSource (g : Env) (dst : Ty) (op : IntFn) (a b : Arg) : Option Ty :=
  if op.compares || op == .cast || op == .bits then
    match a,b with
    | .reg x,_ | _,.reg x => some (g.ty x)
    | _,_ => none
  else some dst

def Env.intArg (g : Env) (ty : Ty) (src : IntDomain) (assign : Bool) : Arg → Prop
  | .reg i => i < g.slots.size ∧ g.ty i = ty
  | .lit n => intWord (src.rep.decode n) = n ∧ (assign = true → src.contains (src.rep.decode n))

instance (g : Env) : Decidable (g.intArg ty src assign a) := by cases a <;> unfold Env.intArg <;> infer_instance

def Scalar (g : Env) (dst : Ty) : ScalarInstr → Prop
  -- An integer domain need not identify a distinct slot type. Raw
  -- words and u64 have the same domain, but register operands still
  -- agree on their declared type. Comparisons produce Boolean bits.
  | .integer i a b =>
    (if i.fn.compares then dst = .boolean ∧ i.dst = .word else dst.intDomain? = some i.dst) ∧
    (i.fn.checked ∨ i.fn == .set ∨ i.dst.unrestricted) ∧
    Found (intSource g dst i.fn a b) fun ty => Found ty.intDomain? fun src =>
      src.rep = i.src ∧ g.intArg ty src (i.fn == .set) a ∧
      ((i.fn.unary ∧ b = .lit 0) ∨ (!i.fn.unary ∧ g.intArg ty src false b))
  | .copy a => dst = g.ty a
  | .project a path => g.project a path = some dst
  | .tag a b => dst = .word ∧ (g.ty a).tagAccess? g.record g.caller.origin = some b
  | .boolSet _ => dst = .boolean
  | .boolXor a b => dst = .boolean ∧ g.ty a = .boolean ∧ g.ty b = .boolean
  | .wordOfBool a => dst = .word ∧ g.ty a = .boolean
  | .octetOfWord _ => dst = .octet
  | .wordOfOctet a => dst = .word ∧ g.ty a = .octet
  | .fromBits p _ | .ofWord p _ => dst = .fp p
  | .bits p a => dst = .word ∧ g.ty a = .fp p
  | .convert p q a => dst = .fp q ∧ g.ty a = .fp p ∧ p ≠ q
  | .neg p a | .sqrt p a => dst = .fp p ∧ g.ty a = .fp p
  | .binary p _ a b => dst = .fp p ∧ g.ty a = .fp p ∧ g.ty b = .fp p
  | .fma p a b c => dst = .fp p ∧ g.ty a = .fp p ∧ g.ty b = .fp p ∧ g.ty c = .fp p

instance : Decidable (Scalar g t op) := by unfold Scalar; split <;> infer_instance

def Env.fields (g : Env) (t : Ty) : Option (List Ty) := do
  if let .array n elem := t then return List.replicate n elem
  let .named n args := t | none
  let r ← g.record n
  guard (r.cases.isEmpty && r.canOpenAt g.caller.layoutSite)
  return (r.fieldsAt args).map (·.ty)

def Env.payload (g : Env) (t : Ty) (tag : Nat) (opening borrowed : Bool) : Option (List Ty) := do
  guard ((t matches .ref _) == borrowed)
  let .named n args := t.referent | none
  let r ← g.record n
  guard (tag < r.cases.length && (r.canOpenFrom (some g.caller.origin) || opening && r.openCases))
  return (r.caseFields args tag).map fun (f,_) => if borrowed then .ref f.ty else f.ty

private def element : Ty → Option Ty
  | .destinations t | .destination t | .array _ t | .arrayPrefix _ t | .cell t | .buf t | .slots t | .compact t | .view _ t | .slice t => some t
  | _ => none

private def sized (t : Ty) := t.referent matches .array .. | .buf _ | .compact _ | .owner |
  .span | .bytes | .mutbytes | .packedBytes .. | .view .. | .slice _ | .host (.slice _)

def Host (g : Env) : HostView.Op → Prop
  | .field d a n f i => g.ty a = .host (.record n) ∧ Found (g.record n) fun r =>
      r.isHostView ∧ Found r.fields[i]? fun field => field.name = f ∧ field.ty = g.ty d
  | .get d a _ => (g.ty a).hostElement? = some (g.ty d)
  | .shareBytes d h => (g.ty h).sharesOctets (g.ty d)
  | .table d home rows => g.ty d = .slice .bytes ∧ g.ty home = .word ∧ ∀ i ∈ rows, g.ty i = .bytes
  | .textEq a b => g.ty a = .host .text ∧ g.ty b = .host .text

instance : Decidable (Host g op) := by unfold Host; split <;> infer_instance

def Ticket (g : Env) (ticket view : Nat) : Prop :=
  (g.ty ticket matches .destination _) ∧ (g.slot ticket).exactRoot? = some (g.slot view).name ∧
  (element (g.ty ticket)).map (Ty.ref ∘ Ty.destinations) = some (g.ty view)

instance : Decidable (Ticket g i j) := by unfold Ticket; infer_instance

def Destination (g : Env) : DestinationOp Nat Arg → Prop
  | .prepare pool _ => (g.ty pool matches .destinations _)
  | .claim ticket view _ | .cancel view ticket => Ticket g ticket view
  | .fill view ticket item => Ticket g ticket view ∧ g.ty ticket = .destination (g.ty item)
  | .finish out pool =>
    (g.ty pool matches .destinations _) ∧ (element (g.ty pool)).map Ty.slots = some (g.ty out)

instance : Decidable (Destination g op) := by unfold Destination; split <;> infer_instance

def Object (g : Env) : ObjectOp Nat Arg → Prop
  | .lend v a n t => (g.ty a).elementLoan? (g.ty v) g.records = some (n,t)
  | .restore a v n t edit => (g.ty a).elementLoan? (g.ty v) g.records = some (n,t) ∧ edit = (g.ty v).isExclusiveView
  | .fill d a n => g.ty d = .array n (g.ty a)
  | .beginPrefix d n => Found (element (g.ty d)) fun t => g.ty d = .arrayPrefix n t
  | .openPrefix d a n | .closePrefix a d n =>
      Found (element (g.ty d)) fun t => g.ty d = .arrayPrefix n t ∧ g.ty a = .array n t
  | .pushPrefix d item n => g.ty d = .arrayPrefix n (g.ty item)
  | .popPrefix d item => (g.ty d matches .arrayPrefix ..) ∧ element (g.ty d) = some (g.ty item)
  | .view d a _ _ opening => (g.ty d).isWindow ∧ (g.ty a).isWindow ∧
      ((g.ty d).isExclusiveView → (g.ty a).isExclusiveView) ∧
      (ObjectShape.opening g.records (g.ty a) (g.ty d)).toOption = some opening
  | .project d a _ pr => (g.ty d).isWindow ∧ (g.ty a).isTypedView ∧
      ((g.ty d).isExclusiveView → (g.ty a).isExclusiveView) ∧
      (ObjectShape.selectWindow g.records ((element (g.ty a)).getD .word)
        (element (g.ty d)) pr.path).toOption = some pr
  | .read d a _ shape => (g.ty a).isTypedView ∧ element (g.ty a) = some (g.ty d) ∧
      shape.describes g.records (g.ty d)
  | .write a _ v shape => g.ty a = .view true (g.ty v) ∧ shape.describes g.records (g.ty v)

instance : Decidable (Object g op) := by unfold Object; split <;> infer_instance

theorem pop_prefix_type (op : Typing.Object g (.popPrefix h i)) :
    ∃ n, g.ty h = .arrayPrefix n (g.ty i) := by
  obtain ⟨b,e⟩ := op
  split at b <;> try contradiction
  rename_i n ty eq
  rw [eq] at e
  exact ⟨n,by rw [eq,Option.some.inj e]⟩

def Bank (g : Env) : IR.Bank → Prop
  | .save n _ => n < g.slots.size
  | .restore d n => n < g.slots.size ∧ g.ty d = .word
  | .copy d _ s .. => g.ty d = .owner ∧ g.ty s = .owner
  | .views d body => g.ty d = .owner ∧ System.viewStructuralOK body
  | .cleanup => True

instance : Decidable (Bank g op) := by unfold Bank; split <;> infer_instance

def Protocol (g : Env) : Vive.Std.ProtocolOp Nat → Prop
  | .sendWord _ i | .recvWord _ i => g.ty i = .word
  | .channel _ | .publication _ | .transaction _ => True

instance : Decidable (Protocol g op) := by unfold Protocol; split <;> infer_instance

def actuals (q : Proc) (ts : List Ty) (args : List Nat) (windows : List CallWindow) : List WindowActual :=
  (args.zip q.args).zipIdx.map fun ((i,s),n) =>
    ⟨i, s.ty.subst (q.params.zip ts), windows.find? (·.position == n)⟩

private def ownedBrand (origin : String) (s : Slot) := s.brand.all (·.owner == origin)

def Application (g : Env) (q : Proc) (ts : List Ty) (args : List Nat) (windows : List CallWindow) : Prop :=
  ts.length = q.params.length ∧ args.length = q.args.length ∧
  (∀ t ∈ ts, Formed g.record g.caller.params false t) ∧
  (windows.map (·.position)).Nodup ∧
  (∀ pair ∈ args.zip q.args, let actual := g.slot pair.1; let formal := pair.2
    (actual.brand = formal.brand ∨ (g.caller.origin = q.origin ∧
      ownedBrand q.origin actual ∧ ownedBrand q.origin formal)) ∧
    (!formal.live ∧ actual.ty.isWindow → actual.ty = formal.ty.subst (q.params.zip ts))) ∧
  (∀ w ∈ windows, Found q.args[w.position]? fun root => root.live ∧
    ∀ s ∈ q.args, !s.ty.isWindow ∧ (s.live ∨ q.liveOnExit true s ∨ q.liveOnExit false s) → root.name ∉ s.roots) ∧
  (∀ a ∈ actuals q ts args windows, (g.ty a.slot = a.formal ∨ (g.ty a.slot).sharedView? = some a.formal) ∧
    (a.window.isSome → a.formal.isByteView)) ∧
  (actuals q ts args windows).Pairwise (fun a b => a.compatible b)

instance : Decidable (Application g q ts args ws) := by
  unfold Application
  generalize actuals q ts args ws = xs
  letI : Decidable (xs.Pairwise (fun a b => a.compatible b)) :=
    decidable_of_iff (WindowSeparation.conflict xs).isNone (by
      rw [Option.isNone_iff_eq_none,WindowSeparation.conflict_none_iff])
  infer_instance

/-- Each constructor states the equations its operand and result types
    must satisfy. The common word and address operands are checked below. -/
def Shape (g : Env) : Op → Prop
  | .destination a => Destination g a
  | .object a => Object g a
  | .joinStart | .choice | .cmp .. => True
  | .boolEq a b => g.ty a = .boolean ∧ g.ty b = .boolean
  | .host a => Host g a
  | .protocol a => Protocol g a
  | .bank a => Bank g a
  | .clear _ => True
  | .lendOctets v s => (g.ty s).lendsOctets (g.ty v)
  | .returnOctets v s edit => (g.ty s).lendsOctets (g.ty v) ∧ (edit = true ↔ g.ty v = .mutbytes)
  | .endLoans ids => ∀ i ∈ ids, g.caller.args.length ≤ i ∧ (g.ty i).isLoan
  | .scalar d expr => Scalar g (g.ty d) expr
  | .set d _ | .countZeros _ d _ | .bin _ d .. | .select _ d .. | .lookup d _ => g.ty d = .word
  | .divmod q r .. => g.ty q = .word ∧ g.ty r = .word ∧ q ≠ r
  | .move a d => a ≠ d ∧ g.ty d = g.ty a ∧ (g.ty a).isBorrowed = false
  | .drop i => (g.ty i).isBorrowed → g.caller.args.length ≤ i ∨ (g.slot i).origins.isSome
  | .pack a ids | .unpack a ids => (a :: ids).Nodup ∧ g.fields (g.ty a) = some (ids.map g.ty)
  | .inject d tag ids => (d :: ids).Nodup ∧ g.payload (g.ty d) tag false false = some (ids.map g.ty)
  | .caseOf s tag ids borrowed => (s :: ids).Nodup ∧ g.payload (g.ty s) tag true borrowed = some (ids.map g.ty)
  | .alloc d _ | .fromWords d _ | .store d .. => g.ty d = .owner
  | .load d a _ => g.ty d = .word ∧ g.ty a ∈ [.owner, .span, .ref .owner]
  | .byteLoad d a .. => g.ty d = .word ∧ (g.ty a).isByteView
  | .octetLoad d a .. => g.ty d = .word ∧ g.ty a = .slice .octet
  | .octetFind d a n _ => g.ty d = .word ∧ g.ty a = .slice .octet ∧ g.ty n = .octet
  | .byteStore a .. => (g.ty a).byteCarrier = .mutbytes
  | .openWindow w => w.dst ≠ w.source ∧ (g.ty w.dst).isByteView ∧ (g.ty w.dst).acceptsByteWindow (g.ty w.source)
  | .openSpan d a .. => g.caller.args.length ≤ d ∧ g.ty d = .span ∧ g.ty a ∈ [.owner, .span, .ref .owner]
  | .openSlice d a .. => ((g.ty a).referent matches .array .. | .buf _ | .compact _ | .slice _) ∧
      (element (g.ty a).referent).map Ty.slice = some (g.ty d)
  | .equalViews d a b => g.ty d = .word ∧
      ((g.ty a).isByteView ∧ (g.ty b).isByteView ∨ (g.ty a).isIntegerSlice ∧ g.ty b = g.ty a)
  | .borrow d a path => (g.project a path).map Ty.ref = some (g.ty d)
  | .borrowCell d a _ => ((g.ty a).referent matches .array .. | .cell _ | .buf _ | .slots _ | .slice _) ∧
      (element (g.ty a).referent).map Ty.ref = some (g.ty d)
  | .relateRefs _ d a b => g.ty d = .word ∧ (g.ty a matches .ref _) ∧ g.ty a = g.ty b
  | .cellStorage dst src narrow =>
    Found (element (g.ty src)) fun t =>
      g.ty src = (if narrow then .buf t else .cell t) ∧ g.ty dst = (if narrow then .cell t else .buf t)
  | .cellNew a e | .cellTake a e => g.ty a = .cell (g.ty e)
  | .exchangeField a _ f e => a ≠ e ∧ (g.ty a matches .slots (.named ..)) ∧
      (element (g.ty a) >>= g.fields >>= (·[f]?)) = some (g.ty e)
  | .init a _ | .shrinkTo a _ | .swap a .. | .copyWithin a .. | .extendWithin a .. | .reverseRange a .. =>
      (g.ty a matches .buf _)
  | .reserve a _ => (g.ty a matches .owner | .buf _ | .slots _)
  | .len d a => g.ty d = .word ∧ sized (g.ty a)
  | .capacity d a => g.ty d = .word ∧ ((g.ty a).referent matches .buf _)
  | .put a e | .take a e => g.ty a = .buf (g.ty e)
  | .exchange a _ e => (g.ty a matches .array .. | .arrayPrefix .. | .buf _) ∧ element (g.ty a) = some (g.ty e)
  | .copyFromSlice a _ _ s | .appendSlice a s =>
      (g.ty a matches .buf _) ∧ (element (g.ty a)).map Ty.slice = some (g.ty s)
  | .compactOpen c b _ | .compactClose b c =>
      (g.ty b matches .buf _) ∧ (element (g.ty b)).map Ty.compact = some (g.ty c)
  | .compactNext c e | .compactNextBack c e | .compactKeep c e => g.ty c = .compact (g.ty e)
  | .compactLast d c => (g.ty c matches .compact _) ∧ (element (g.ty c)).map Ty.ref = some (g.ty d)
  | .releaseEmpty a => (g.ty a matches .buf _ | .slots _)
  | .sinit a .. | .smoveWithin a .. | .srotate a .. => (g.ty a matches .slots _)
  | .shas a .. => ((g.ty a).referent matches .slots _)
  | .slen d a | .scap d a | .smask d a .. | .sfind d a .. =>
      g.ty d = .word ∧ ((g.ty a).referent matches .slots _)
  | .sput a _ e | .stake a _ e => g.ty a = .slots (g.ty e)
  | .smove a _ b _ => (g.ty a matches .slots _) ∧ g.ty a = g.ty b
  | .hash d _ => g.ty d = .word
  | .hashRef d a => g.ty d = .word ∧ (g.ty a matches .ref _)
  | .equal a b => g.ty a = g.ty b
  | .compareKeys d a b => g.ty d = .word ∧ g.ty a = g.ty b
  | .call name ts args ws => Found (g.callee name) (fun q => Application g q ts args ws)

instance : Decidable (Shape g op) := by unfold Shape; split <;> infer_instance

/-- Numbered storage places and register operands in the allocated frame.
    Integer expressions have typed register domains instead of plain words. -/
def operands (op : Op) : List (IR.Role × Nat) × List Nat :=
  op.foldOperands ([],[]) (fun s r i => ((r,i) :: s.1,s.2)) fun s w =>
    match w with | .lit _ => s | .reg i => (s.1,i :: s.2)

def HasOperands (g : Env) (op : Op) : Prop :=
  Shape g op ∧ (∀ v ∈ (operands op).1, v.2 < g.slots.size) ∧
    ∀ i ∈ (operands op).2, i < g.slots.size ∧ ((op matches .scalar _ (.integer ..)) ∨ g.ty i = .word)

instance : Decidable (HasOperands g op) := by unfold HasOperands; infer_instance

-- Generate the instruction equations once for all proofs that use them.
attribute [local simp] Shape Scalar

end Vive.Core.Typing
