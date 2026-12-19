-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Environment
import Vive.Core.Typing.Records
import Vive.Core.Typing.Objects
import Vive.Core.IR.Object.Selection
import Vive.Core.IR.PositionWindows
import Vive.Core.TypeBindings
import Vive.Core.Check.Operands
import Vive.Core.Check.CallTyping.Windows
import Vive.SystemViewCheck

/-! Declarative typing for allocated instructions. Slot numbers, type arguments,
    field paths and branch targets are the ones consumed by Reference and native
    lowering. No rule parses an opcode string or invokes the source resolver. -/
namespace Vive.Core.Typing

attribute [local instance] decideDistinct

/-- Propagation can replace the last typed register with a literal.
    The checked instruction still carries its source representation. -/
def intSource (g : Env) (dst : Ty) (op : IntOp) (a b : Arg) : Ty :=
  if op.fn.compares || op.fn == .cast || op.fn == .bits then
    match a,b with
    | .reg x,_ | _,.reg x => g.ty x
    | _,_ => .ofIntDomain (.full op.src)
  else dst

def Env.intArg (g : Env) (ty : Ty) (src : IntDomain) (assign : Bool) : Arg → Prop
  | .reg i => i < g.slots.size ∧ g.ty i = ty
  | .lit n => src.rep.canonical n = n ∧ (assign = true → src.contains (src.rep.decode n))

instance (g : Env) : Decidable (g.intArg ty src assign a) := by cases a <;> unfold Env.intArg <;> infer_instance

def Env.countArg (g : Env) : Arg → Prop
  | .reg i => i < g.slots.size ∧ (g.ty i).intDomain?.isSome
  | .lit _ => True

instance (g : Env) : Decidable (g.countArg a) := by cases a <;> unfold Env.countArg <;> infer_instance

def Env.rightArg (g : Env) (fn : IntFn) (ty : Ty) (src : IntDomain) (b : Arg) : Prop :=
  if fn.shifts then g.countArg b else g.intArg ty src false b

instance (g : Env) : Decidable (g.rightArg fn ty src b) := by unfold Env.rightArg; infer_instance

def Env.floatInteger (g : Env) (r : IntRep) (arg : Arg) :=
  let ty := match arg with | .lit _ => Ty.integer (.structural (.full r)) | .reg i => g.ty i
  Found ty.intDomain? fun src => src.rep = r ∧ g.intArg ty src false arg

instance (g : Env) : Decidable (g.floatInteger r a) := by unfold Env.floatInteger; infer_instance

def Scalar (g : Env) (dst : Ty) : ScalarInstr → Prop
  -- An integer domain need not identify a distinct slot type. Raw
  -- words and u64 have the same domain, but register operands still
  -- agree on their declared type. Comparisons produce Boolean bits.
  | .integer i a b =>
    (if i.fn.compares then dst = .boolean ∧ i.dst = .word else dst.intDomain? = some i.dst) ∧
    (i.fn.checked ∨ i.fn == .set ∨ i.dst.unrestricted) ∧
    let ty := intSource g dst i a b
    Found ty.intDomain? fun src =>
      src.rep = i.src ∧ g.intArg ty src (i.fn == .set) a ∧
      ((i.fn.unary ∧ b = .lit 0) ∨ (!i.fn.unary ∧ g.rightArg i.fn ty src b))
  | .copy a => dst = g.ty a
  | .project a path => g.project a path = some dst
  | .tag a b => dst = .word ∧ (g.ty a).tagAccess? g.record g.caller.origin = some b
  | .boolSet _ => dst = .boolean
  | .boolXor a b => dst = .boolean ∧ g.ty a = .boolean ∧ g.ty b = .boolean
  | .wordOfBool a => dst = .word ∧ g.ty a = .boolean
  | .octetOfWord _ => dst = .octet
  | .wordOfOctet a => dst = .word ∧ g.ty a = .octet
  | .fromBits p _ => dst = .fp p
  | .ofInt p r a => dst = .fp p ∧ g.floatInteger r a
  | .toInt p d a => dst.intDomain? = some d ∧ g.ty a = .fp p
  | .bits p a => dst = .word ∧ g.ty a = .fp p
  | .convert p q a => dst = .fp q ∧ g.ty a = .fp p ∧ p ≠ q
  | .neg p a | .sqrt p a => dst = .fp p ∧ g.ty a = .fp p
  | .binary p _ a b => dst = .fp p ∧ g.ty a = .fp p ∧ g.ty b = .fp p
  | .fma p a b c => dst = .fp p ∧ g.ty a = .fp p ∧ g.ty b = .fp p ∧ g.ty c = .fp p

instance : Decidable (Scalar g t op) := by unfold Scalar; split <;> infer_instance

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
  | .reborrow d a => (g.ty d).acceptsWholeLoan (g.ty a)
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

private def preparedActuals (q : Proc) (ts : List Ty) (args : List Nat) (ws : List CallWindow) : List WindowActual :=
  let pairs := args.zip q.args
  let positions := if ws.tail.isEmpty then none else some (CallWindow.byPosition pairs.length ws id)
  let bindings := q.params.zip ts
  pairs.zipIdx.map fun ((i,s),n) =>
    let window := match positions with
      | none => ws.find? (·.position == n)
      | some p => p[n]?.join
    ⟨i,s.ty.subst bindings,window⟩

@[csimp] private theorem actuals_eq : actuals = preparedActuals := by
  funext q ts args ws
  unfold actuals preparedActuals
  apply List.map_congr_left
  rintro ⟨⟨i,s⟩,n⟩ used
  have inside : n < (args.zip q.args).length :=
    (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp used)).1
  by_cases small : ws.tail.isEmpty
  · simp only [small,if_true]
  · simp only [if_neg small,Option.map_id,id_eq,(CallWindow.byPosition_eq ws id inside).2]

/-- A projected argument must be live and preserve every live position's backing. -/
def Projectable (q : Proc) (w : CallWindow) : Prop :=
  Found q.args[w.position]? fun root => root.live ∧
    ∀ s ∈ q.args, !s.ty.isWindow ∧ (s.live ∨ q.liveOnExit true s ∨ q.liveOnExit false s) → root.name ∉ s.roots

private theorem projectable_iff (q : Proc) (w : CallWindow) :
    Projectable q w ↔ Found q.args[w.position]? (·.live = true) ∧
      ¬q.args[w.position]?.any (fun root => q.positionUses root.name) := by
  unfold Projectable
  cases q.args[w.position]? with
  | none => simp [Found]
  | some root =>
    have found (p : Slot → Prop) : Found (some root) p ↔ p root := by simp [Found]
    simp only [found,Option.any_some,Proc.positionUses,List.any_eq_true,
      Bool.and_eq_true,Bool.or_eq_true,or_assoc,List.contains_iff_mem]
    constructor
    · rintro ⟨live,ok⟩
      exact ⟨live,fun ⟨s,hit,⟨pos,name⟩,held⟩ => ok s hit ⟨pos,held⟩ name⟩
    · rintro ⟨live,free⟩
      exact ⟨live,fun s hit ⟨pos,held⟩ name => free ⟨s,hit,⟨pos,name⟩,held⟩⟩

private def decideProjections (q : Proc) (ws : List CallWindow) : Decidable (∀ w ∈ ws, Projectable q w) :=
  match ws with
  | [] => isTrue (by simp)
  | w :: rest =>
    let slots := q.args.toArray
    decidable_of_iff ((∀ v ∈ w :: rest, Found slots[v.position]? (·.live = true)) ∧ q.projectsPosition (w :: rest) = false)
      (by simp only [slots,List.getElem?_toArray,Proc.projectsPosition_eq,List.any_eq_false,projectable_iff,forall_and])

/-- A defining file can lend its own fields as ordinary places.
    A branded formal requires its identity or the defining file's authority. -/
abbrev Brand (d f : Proc) (a s : Slot) :=
  a.brand = s.brand ∨ a.brand.all (·.owner == d.origin) ∧
    (s.brand = none ∨ d.origin = f.origin ∧ s.brand.all (·.owner == d.origin))

def Application (g : Env) (q : Proc) (ts : List Ty) (args : List Nat) (windows : List CallWindow) : Prop :=
  ts.length = q.params.length ∧ args.length = q.args.length ∧
  (∀ t ∈ ts, Formed g.record g.caller.params false t) ∧
  (windows.map (·.position)).Nodup ∧
  (∀ pair ∈ args.zip q.args, let actual := g.slot pair.1; let formal := pair.2
    Brand g.caller q actual formal ∧
    (!formal.live ∧ actual.ty.isWindow → actual.ty = formal.ty.subst (q.params.zip ts))) ∧
  (∀ w ∈ windows, Projectable q w) ∧
  (∀ a ∈ actuals q ts args windows, (g.ty a.slot = a.formal ∨ (g.ty a.slot).lendsView a.formal) ∧
    (a.window.isSome → a.formal.isWindow)) ∧
  (actuals q ts args windows).Pairwise (fun a b => a.compatible b)

instance : Decidable (Application g q ts args ws) := by
  unfold Application
  generalize actuals q ts args ws = xs
  letI := decideProjections q ws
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
  | .lend v a n t => (g.ty a).elementLoan? (g.ty v) g.records = some (n,t)
  | .restore a v n t edit => (g.ty a).elementLoan? (g.ty v) g.records = some (n,t) ∧ edit = (g.ty v).isExclusiveView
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
  | .byteLoad d a .. => g.ty d = .word ∧ (g.ty a).octetCarrier.isByteView
  | .octetLoad d a .. => g.ty d = .word ∧ g.ty a = .slice .octet
  | .octetFind d a n _ => g.ty d = .word ∧ g.ty a = .slice .octet ∧ g.ty n = .octet
  | .byteStore a .. => (g.ty a).octetCarrier = .mutbytes
  | .openWindow w => w.dst ≠ w.source ∧ (g.ty w.dst).octetCarrier.isByteView ∧ (g.ty w.dst).acceptsByteWindow (g.ty w.source)
  | .openSpan d a .. => g.caller.args.length ≤ d ∧ g.ty d = .span ∧ g.ty a ∈ [.owner, .span, .ref .owner]
  | .openSlice d a .. => ((g.ty a).referent matches .array .. | .buf _ | .compact _ | .slice _) ∧
      (element (g.ty a).referent).map Ty.slice = some (g.ty d)
  | .equalViews d a b => g.ty d = .word ∧
      ((g.ty a).octetCarrier.isByteView ∧ (g.ty b).octetCarrier.isByteView ∨ (g.ty a).isIntegerSlice ∧ g.ty b = g.ty a)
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
  | .put a e | .take a e | .fillRange a _ _ e => g.ty a = .buf (g.ty e)
  | .exchange a _ e => (g.ty a matches .array .. | .arrayPrefix .. | .buf _) ∧ element (g.ty a) = some (g.ty e)
  | .copyFromSlice a _ _ s | .appendSlice a s =>
      (g.ty a matches .buf _) ∧ (element (g.ty a)).map Ty.slice = some (g.ty s)
  | .compactOpen c b _ | .compactClose b c =>
      (g.ty b matches .buf _) ∧ (element (g.ty b)).map Ty.compact = some (g.ty c)
  | .compactNext c e | .compactNextBack c e | .compactKeep c e => g.ty c = .compact (g.ty e)
  | .compactLast d c => (g.ty c matches .compact _ | .ref (.compact _)) ∧
      (element (g.ty c).referent).map Ty.ref = some (g.ty d)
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
  | .openScalar d operation args =>
    let ids := OpenArg.reads args
    let source := g.ty (ids.head?.getD d)
    ((g.ty d matches .var _) ∨ ids.any (fun i => g.ty i matches .var _)) ∧
    match operation with
    | .integer fn =>
      let source := if fn.shifts then g.ty d else source
      (if fn.compares then g.ty d = .boolean else (g.ty d).admitsInteger) ∧
      fn.admitsSource source ∧ (fn.compares ∨ fn == .cast ∨ fn == .bits ∨ source = g.ty d) ∧
      args.length = (if fn.unary then 1 else 2) ∧
      if fn.shifts then
        (∀ i ∈ OpenArg.reads (args.take 1), g.ty i = source) ∧
        (∀ i ∈ OpenArg.reads (args.drop 1), (g.ty i).admitsInteger)
      else ∀ i ∈ ids, g.ty i = source
    | .floating fn => fn.accepts (g.ty d) (args.map (OpenArg.map g.ty))
  | .call name ts args ws => Found (g.callee name) (fun q => Application g q ts args ws)

instance : Decidable (Shape g op) := by
  unfold Shape
  split <;> try infer_instance
  cases ‹OpenFn› <;> infer_instance

def scalarInt (op : Op) := op matches .scalar _ (.integer ..) | .scalar _ (.ofInt ..)

def HasOperands (g : Env) (op : Op) : Prop :=
  Shape g op ∧ (∀ v ∈ (operands op).1, v.2 < g.slots.size) ∧
    ∀ i ∈ (operands op).2, i < g.slots.size ∧ (scalarInt op ∨ g.ty i = .word)

instance : Decidable (HasOperands g op) := by unfold HasOperands; infer_instance

-- Generate the instruction equations once for all proofs that use them.
attribute [local simp] Shape Scalar

end Vive.Core.Typing
