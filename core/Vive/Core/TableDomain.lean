-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.IR.Comparison

/-! A certificate for a computed table whose remaining ordinals
    all reach a plain refusal. The prefix may build local scratch.
    It cannot change the input, publish the result, call user code
    or loop. -/
namespace Vive.Core.TableDomain

/-- Cover the argument's physical unsigned storage, including values
    that a host may supply outside a narrower declared refinement. -/
def coversStorage (ty : Ty) (count : Nat) : Bool :=
  ty.intDomain?.any fun d => !d.rep.signed && 2 ^ d.rep.bits ≤ count

theorem coversStorage_bound (covered : coversStorage ty count) (domain : ty.intDomain? = some d)
    (key : BitVec d.rep.bits) : d.rep.signed = false ∧ key.toNat < count := by
  simp [coversStorage,domain] at covered
  exact ⟨covered.1,Nat.lt_of_lt_of_le key.isLt covered.2⟩

inductive Kind where
  | unknown | ordinal | word | array | value
  | empty | field (head tail : Kind)
  deriving DecidableEq, Inhabited

/-- The frame shape fixes where scratch slots begin throughout the prefix. -/
structure Context where
  firstLocal : Nat
  cells : Array Kind

abbrev Context.set! (c : Context) (i : Nat) (k : Kind) : Context :=
  {c with cells := c.cells.set! i k}

def initial (locals : Nat) (inPlace := false) : Context :=
  let results := if inPlace then 0 else 1
  ⟨1 + results, #[.ordinal] ++ Array.replicate (locals + results) .unknown⟩

abbrev Writable (c : Context) (dst : Nat) :=
  c.firstLocal ≤ dst ∧ dst < c.cells.size

inductive Numeric (c : Context) : Arg → Kind → Prop where
  | lit : Numeric c (.lit n) .word
  | ordinal (cell : c.cells[i]? = some .ordinal) : Numeric c (.reg i) .ordinal
  | word (cell : c.cells[i]? = some .word) : Numeric c (.reg i) .word

private def numeric? (c : Context) (a : Arg) : Option {k // Numeric c a k} :=
  match a with
  | .lit _ => some ⟨.word,.lit⟩
  | .reg i =>
    match h : c.cells[i]? with
    | some .ordinal => some ⟨.ordinal,.ordinal h⟩
    | some .word => some ⟨.word,.word h⟩
    | _ => none

/-- Inspection reads all fields from the original frame. Packing moves
    each one into a product, recording the kinds of its nested fields. -/
inductive Gather (source : Context) : Context → List Nat → Kind → Context → Prop where
  | nil : Gather source c [] .empty c
  | cons (src : Writable c i) (cell : source.cells[i]? = some k) (live : k ≠ .unknown)
      (rest : Gather source (c.set! i .unknown) fields tail moved) :
      Gather source c (i::fields) (.field k tail) moved

private def gather? (source c : Context) (fields : List Nat) :
    Option {r : Kind × Context // Gather source c fields r.1 r.2} := do
  match fields with
  | [] => return ⟨(.empty,c),.nil⟩
  | i::fs =>
    match cell : source.cells[i]? with
    | none => none
    | some k =>
      if ok : Writable c i ∧ k ≠ .unknown then
        let ⟨(tail,moved),rest⟩ ← gather? source (c.set! i .unknown) fs
        return ⟨(.field k tail,moved),.cons ok.1 cell ok.2 rest⟩
      else none

inductive Scatter : Context → List Nat → Kind → Context → Prop where
  | nil : Scatter c [] .empty c
  | cons (dst : Writable c i) (rest : Scatter (c.set! i k) fields tail out) :
      Scatter c (i::fields) (.field k tail) out

private def scatter? (c : Context) (fields : List Nat) (k : Kind) :
    Option {out // Scatter c fields k out} := do
  match fields, k with
  | [], .empty => return ⟨c,.nil⟩
  | i::fs, .field head tail =>
    if ok : Writable c i then
      let ⟨out,rest⟩ ← scatter? (c.set! i head) fs tail
      return ⟨out,.cons ok rest⟩
    else none
  | _, _ => none

/-- A successful local instruction changes only the recorded slots.
    A refused exchange retains the incoming frame. -/
inductive Local (c : Context) : Op → Context → Prop where
  | set (dst : Writable c i) (src : Numeric c arg k) :
      Local c (.set i arg) (c.set! i k)
  | bin (dst : Writable c i) (lhs : Numeric c a x) (rhs : Numeric c b y) :
      Local c (.bin fn i a b) (c.set! i .word)
  | fill (dst : Writable c i) (src : Numeric c (.reg j) k) :
      Local c (.object (.fill i j n)) (c.set! i .array)
  | exchange (dst : Writable c i) (cell : c.cells[i]? = some .array) (index : Numeric c arg x)
      (item : Writable c j) (src : Numeric c (.reg j) y) :
      Local c (.exchange i arg j) ((c.set! i .array).set! j .unknown)
  | scalar (dst : Writable c i) (evaluated : op.eval a b = some n) :
      Local c (.scalar i (.integer op (.lit a) (.lit b))) (c.set! i .value)
  | pack (inputs : Gather c c fields k moved) (dst : Writable moved i) :
      Local c (.pack i fields) (moved.set! i k)
  | unpack (src : Writable c i) (cell : c.cells[i]? = some k) (outputs : Scatter (c.set! i .unknown) fields k out) :
      Local c (.unpack i fields) out
  | clear (dst : Writable c i) : Local c (.clear i) (c.set! i .unknown)

private def step? (c : Context) (op : Op) : Option {next // Local c op next} := do
  match op with
  | .set dst src =>
    if h : Writable c dst then
      let ⟨_,a⟩ ← numeric? c src
      return ⟨_,.set h a⟩
    else none
  | .bin _ dst a b =>
    if h : Writable c dst then
      let ⟨_,x⟩ ← numeric? c a
      let ⟨_,y⟩ ← numeric? c b
      return ⟨_,.bin h x y⟩
    else none
  | .object (.fill dst src _) =>
    if h : Writable c dst then
      let ⟨_,x⟩ ← numeric? c (.reg src)
      return ⟨_,.fill h x⟩
    else none
  | .exchange array index item =>
    if h : Writable c array ∧ c.cells[array]? = some .array ∧ Writable c item then
      let ⟨_,x⟩ ← numeric? c index
      let ⟨_,y⟩ ← numeric? c (.reg item)
      return ⟨_,.exchange h.1 h.2.1 x h.2.2 y⟩
    else none
  | .scalar dst (.integer f (.lit a) (.lit b)) =>
    match evaluated : f.eval a b with
    | some _ => if ok : Writable c dst then return ⟨_,.scalar ok evaluated⟩ else none
    | none => none
  | .pack dst fields =>
    let ⟨(_,moved),inputs⟩ ← gather? c c fields
    if ok : Writable moved dst then return ⟨_,.pack inputs ok⟩ else none
  | .unpack src fields =>
    match cell : c.cells[src]? with
    | some k =>
      if ok : Writable c src then
        let ⟨out,outputs⟩ ← scatter? (c.set! src .unknown) fields k
        return ⟨out,.unpack ok cell outputs⟩
      else none
    | none => none
  | .clear dst => if h : Writable c dst then return ⟨_,.clear h⟩ else none
  | _ => none

def mayRefuse : Op → Bool
  | .exchange .. => true
  | _ => false

/-- The actual local provider of a checked literal lookup. -/
inductive Getter (p : Checked) (count : Nat) (name : String) : Prop where
  | intro (resolved : p.findProc? name = some q)
      (source : q.decl.linkageOrigin.isNone) (native : q.decl.nativeLeaf.isNone)
      (first : q.code[0]? = some (.step (.lookup 0 t) yes no))
      (fits : t.words.size ≤ count) (deny : q.code[no]? = some (.ret false))

/-- Share the package's index and keep the certificate about the original provider. -/
abbrev Lookup (p : Checked) := (name : String) → {hit : Option CheckedProc // p.findProc? name = hit}

private def getter? (find : Lookup p) (count : Nat) (name : String) : Option (PLift (Getter p count name)) :=
  match find name with
  | ⟨some q,h⟩ =>
    if localBody : q.decl.linkageOrigin.isNone ∧ q.decl.nativeLeaf.isNone then
      match first : (q.code[0]? : Option Instr) with
      | some (.step (.lookup 0 t) _ no) =>
        if fits : t.words.size ≤ count then
          match deny : (q.code[no]? : Option Instr) with
          | some (.ret false) => some ⟨.intro h localBody.1 localBody.2 first fits deny⟩
          | _ => none
        else none
      | _ => none
    else none
  | ⟨none,_⟩ => none

/-- Facts available when the computed prefix is missed. A copied
    ordinal has the same lower bound as the incoming index. -/
def exterior (c : Context) (count : Nat) : Arg → Option (UInt64 × UInt64)
  | .lit n => some (n,n)
  | .reg i =>
    if c.cells[i]? = some .ordinal then some (count.toUInt64,UInt64.size.pred.toUInt64) else none

def exteriorTest (c : Context) (count : Nat) (cmp : IR.Cmp) (a b : Arg) : Option Bool := do
  let (alo,ahi) ← exterior c count a
  let (blo,bhi) ← exterior c count b
  cmp.onIntervals alo ahi blo bhi

inductive Fails (p : Checked) (q : CheckedProc) (count : Nat) : Nat → Context → Prop where
  | deny (atReturn : q.code[pc]? = some (.ret false)) : Fails p q count pc c
  | test (atTest : q.code[pc]? = some (.step (.cmp cmp a b) yes no))
      (known : exteriorTest c count cmp a b = some take)
      (rest : Fails p q count (if take then yes else no) c) : Fails p q count pc c
  | read (atRead : q.code[pc]? = some (.step (.lookup i t) yes no))
      (index : c.cells[i]? = some .ordinal) (fits : t.words.size ≤ count)
      (deny : q.code[no]? = some (.ret false)) : Fails p q count pc c
  | call (atCall : q.code[pc]? = some (.step (.call name [] [i] []) yes no))
      (index : c.cells[i]? = some .ordinal) (lookup : Getter p count name)
      (deny : q.code[no]? = some (.ret false)) : Fails p q count pc c
  | step (atStep : q.code[pc]? = some (.step op yes no)) (proc : Local c op next)
      (deny : mayRefuse op = true → q.code[no]? = some (.ret false))
      (rest : Fails p q count yes next) : Fails p q count pc c

private def denial? (q : CheckedProc) (n : Nat) : Option (PLift (q.code[n]? = some (.ret false))) :=
  match q.code[n]? with
  | some (.ret false) => some ⟨rfl⟩
  | _ => none

private def certify? (find : Lookup p) (q : CheckedProc) (count fuel pc : Nat) (c : Context) :
    Option (PLift (Fails p q count pc c)) := do
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match hit : q.code[pc]? with
    | some (.ret false) => return ⟨.deny hit⟩
    | some (.step (.cmp cmp a b) yes no) =>
      match known : exteriorTest c count cmp a b with
      | some take =>
        let ⟨rest⟩ ← certify? find q count fuel (if take then yes else no) c
        return ⟨.test hit known rest⟩
      | none => none
    | some (.step (.lookup i table) _ no) =>
      if ok : c.cells[i]? = some .ordinal ∧ table.words.size ≤ count then
        let ⟨deny⟩ ← denial? q no
        return ⟨.read hit ok.1 ok.2 deny⟩
      else none
    | some (.step (.call name [] [i] []) _ no) =>
      if alias : c.cells[i]? = some .ordinal then
        let ⟨lookup⟩ ← getter? find count name
        let ⟨deny⟩ ← denial? q no
        return ⟨.call hit alias lookup deny⟩
      else none
    | some (.step op yes no) =>
      let ⟨next,proc⟩ ← step? c op
      let ⟨rest⟩ ← certify? find q count fuel yes next
      if stop : mayRefuse op then
        let ⟨deny⟩ ← denial? q no
        return ⟨.step hit proc (fun _ => deny) rest⟩
      else return ⟨.step hit proc (fun h => (stop h).elim) rest⟩
    | _ => none

abbrev Outside (p : Checked) (q : CheckedProc) (count : Nat) (inPlace := false) :=
  Fails p q count 0 (initial q.decl.locals.length inPlace)

def outside? (find : Lookup p) (q : CheckedProc) (count : Nat) (inPlace := false) : Option (PLift (Outside p q count inPlace)) :=
  certify? find q count q.code.size 0 (initial q.decl.locals.length inPlace)

end Vive.Core.TableDomain
