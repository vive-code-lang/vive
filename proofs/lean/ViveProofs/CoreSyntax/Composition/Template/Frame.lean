-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Immediate
import ViveProofs.CoreSyntax.Composition.Procedure
import ViveProofs.CoreSyntax.Composition.Decision
import ViveProofs.CoreSyntax.Composition.Partition
import ViveProofs.Parser.Family.Assembly.Rebind

/-! A family can supply a physical procedure or method keyword and
    select its contract markers and instructions. Derive supplied words over
    their original spelling and read the linked Core grammar with
    each operand hole represented by its formal name. -/
namespace ViveProofs.CoreSyntax.Composition.Template
open Grammar (Rules Derives)
open Vive.Surface (lex)
open Parser.Family.Assembly (formals)

def Supplied (sg : Rules) (ns : Array String) (word : String) :=
  ∃ ts, lex "<keyword>" word 1 = .ok ts ∧
    Derives sg (Grammar.Layout.Template.scope (some ns) ts.toList.dropLast)
      (.ref "template-keyword") ts.toList.dropLast

instance : Decidable (Supplied sg ns word) := found _ _ (fun _ => inferInstance)

def form (ns : Array String) : String → String :=
  let env := formals ns
  fun row => Vive.Surface.Frame.Substitution.text row env

/-- The marker is outside the alphabet of a supplied keyword. Its
    fixed pieces still appear in order in the operand-shape witness. -/
private def spelling (ns : Array String) (key : String) : List String :=
  let env := Std.HashMap.ofList (ns.toList.map fun name => (name,"*"))
  (Vive.Surface.Frame.Substitution.text key env).splitOn "*"

private def remaining : List String → String → Bool
  | [],s => s.isEmpty
  | [last],s => s.endsWith last
  | a::b::more,s =>
    if a.isEmpty then remaining (b::more) s
    else match s.splitOn a with
      | start::_::_ => remaining (b::more) (s.drop (start.length+a.length))
      | _ => false

private def fits (parts : List String) (s : String) : Bool :=
  match parts with
  | first::xs => s.startsWith first && remaining xs (s.drop first.length)
  | [] => false

def Spells (sg : Rules) (ns : Array String) (key literal : String) :=
  key = literal ∨ Supplied sg ns key ∧ fits (spelling ns key) literal

instance : Decidable (Spells sg ns key literal) := by unfold Spells; infer_instance

def Closes (sg : Rules) (ns : Array String) : List String → Prop
  | [key] => Spells sg ns key "end"
  | _ => False

instance : DecidablePred (Closes sg ns) := fun ws => by
  unfold Closes
  split <;> infer_instance

private def candidates (sg : Rules) (ns : Array String) (raw : Option String) : Option (List String) := do
  let key ← raw
  if Supplied sg ns key then some (spelling ns key) else none

private def openWords : Grammar.Vocabulary (String × Option (List String)) where
  literal key w := Ebnf.vocabulary.literal key w.1 || w.2.any (fits · key)
  token kind w := Ebnf.vocabulary.token kind w.1

/-- A literal role may have a selected spelling. A token leaf keeps
    its ordinary name, value or label. -/
private def marks (g : Rules) : Grammar.Tree → Grammar.Rule → List (Option String)
  | .leaf, .literal word => [some word]
  | .leaf, .token _ => [none]
  | .ref t, .ref name => ((g.lookup name).map (marks g t)).getD []
  | .seq l r, .seq a b => marks g l a ++ marks g r b
  | .left l, .alt a _ => marks g l a
  | .right r, .alt _ b => marks g r b
  | .some t, .optional a => marks g t a
  | .more t rest, .many a => marks g t a ++ marks g rest (.many a)
  | _,_ => []

private def requestIndex (ws : List String) :=
  if ws.head?.any (·.endsWith ":") then 1 else 0

private def roles (sg cg : Rules) (ns : Array String) (initial : Bool) (raw ws : List String) : List (Option String) := Id.run do
  let first := requestIndex raw
  let args := (ws.zipIdx.drop first).map fun (text,i) => (text,candidates sg ns raw[i]?)
  unless args.any (·.2.isSome) do return []
  if initial && first == 0 then
    if let some (_,some parts) := args.head? then
      if fits parts "locals" && decide (Ebnf.StorageProc.Directive cg ("locals"::ws.tail)) then
        return [some "locals"]
    let rule := Grammar.Rule.ref "storage-directive"
    if let some tree := Grammar.search cg openWords rule (args ++ [("\n",none)]) then
      return marks cg tree rule
  let rule := Grammar.Rule.ref "storage-instruction"
  let some tree := Grammar.search cg openWords rule args | return []
  return List.replicate first none ++ marks cg tree rule

/-- Every change beyond formal-name substitution occupies a bound
    keyword position and retains the fixed pieces of its spelling. -/
def WordOrigins (sg : Rules) (ns : Array String) (raw ws : List String) (first : Nat) (out : List String) :=
  out.length = ws.length ∧ ∀ i : Nat, out[i]? = ws[i]? ∨
    ∃ key name, first ≤ i ∧ raw[i]? = some key ∧ Supplied sg ns key ∧
      fits (spelling ns key) name ∧ out[i]? = some name

private def project (sg : Rules) (ns : Array String) (raw ws : List String) (first : Nat)
    (want : Nat → Option String) : List String :=
  ws.zipIdx.map fun (w,i) =>
    match want i,raw[i]? with
    | some name,some key =>
      if first ≤ i ∧ Supplied sg ns key ∧ fits (spelling ns key) name then name else w
    | _,_ => w

private theorem projected (sg ns raw ws first want) :
    WordOrigins sg ns raw ws first (project sg ns raw ws first want) := by
  refine ⟨by simp [project],?_⟩
  intro i
  simp only [project,List.getElem?_map,List.getElem?_zipIdx,Nat.zero_add]
  cases ws[i]? with
  | none => exact .inl rfl
  | some w =>
    dsimp only [Option.map]
    cases chosen : want i with
    | none => exact .inl rfl
    | some name =>
      cases at_ : raw[i]? with
      | none => exact .inl rfl
      | some key =>
        dsimp only
        split
        next h => exact .inr ⟨key,name,h.1,rfl,h.2.1,h.2.2,rfl⟩
        · exact .inl rfl

/-- A selected frame keyword occupies one header or clause position.
    Choose a compatible spelling for the authored shape. The module
    reader derives the actual declaration after substitution. -/
def frameWords (sg : Rules) (ns : Array String) (header : Bool) (s : String) :=
  let raw := words false s
  let at_ := if header && raw.head? == some "pub" then 1 else 0
  let keys := if header then ["frame"] else ["expose","state"]
  let chosen := raw[at_]?.bind fun key => keys.find? fun k => decide (Spells sg ns key k)
  project sg ns raw (words false (form ns s)) 0 (fun i => if i == at_ then chosen else none)

theorem frameWords_origin (sg ns header s) :
    WordOrigins sg ns (words false s) (words false (form ns s)) 0 (frameWords sg ns header s) := by
  unfold frameWords
  dsimp only
  exact projected ..

def instruction (sg cg : Rules) (ns : Array String) (initial : Bool) (s : String) :=
  let raw := words false s
  let ws := words false (form ns s)
  let changes := roles sg cg ns initial raw ws
  project sg ns raw ws (requestIndex raw) (fun i => changes[i]?.join)

def InstructionOrigin (sg : Rules) (ns : Array String) (s : String) :=
  let raw := words false s
  WordOrigins sg ns raw (words false (form ns s)) (requestIndex raw)

theorem instruction_origin (sg cg ns initial s) : InstructionOrigin sg ns s (instruction sg cg ns initial s) := by
  unfold InstructionOrigin instruction
  dsimp only
  exact projected ..

/-- Only the prefix before the first instruction can contain directives. -/
def instructions (sg cg : Rules) (ns : Array String) : Bool → List String → List (List String)
  | _, [] => []
  | initial,s::xs =>
    let row := instruction sg cg ns initial s
    row :: instructions sg cg ns (initial && Ebnf.StorageProc.starts row) xs

theorem instructions_origin (sg cg ns initial xs) :
    let ys := instructions sg cg ns initial xs
    ys.length = xs.length ∧ ∀ p ∈ xs.zip ys, InstructionOrigin sg ns p.1 p.2 := by
  induction xs generalizing initial with
  | nil => simp [instructions]
  | cons s xs ih =>
    let row := instruction sg cg ns initial s
    let next := initial && Ebnf.StorageProc.starts row
    obtain ⟨size,tail⟩ := ih next
    simp only [instructions,List.length_cons,List.zip_cons_cons,List.forall_mem_cons]
    exact ⟨congrArg Nat.succ size,instruction_origin ..,tail⟩

private def visibility : List (List String) := [[],["pub"],["pub","policy"]]

def heading (ns : Array String) (ws v : List String) (kind : String) :=
  v ++ kind :: (ws.drop (v.length+1)).map (form ns)

/-- Only visible inputs may supply a keyword. A literal trailing
    authority clause may contain braces. -/
def Introduces (sg : Rules) (ns : Array String) (ws v : List String) (kind : String) :=
  (∀ p ∈ ws.zip v, Spells sg ns p.1 p.2) ∧
    (∃ key ∈ ws[v.length]?.toList, Spells sg ns key kind) ∧
    ∀ w ∈ Header.refusal (heading ns ws v kind), w.contains '{' = false

instance : Decidable (Introduces sg ns ws v kind) := by unfold Introduces; infer_instance

/-- Recover the original words before the keyword and on its right. -/
theorem Introduces.origin (h : Introduces sg ns ws v kind) :
    ∃ before key rest, ws = before ++ key :: rest ∧ before.length = v.length ∧
      (∀ p ∈ ws.zip v, Spells sg ns p.1 p.2) ∧ Spells sg ns key kind ∧
      heading ns ws v kind = v ++ kind :: rest.map (form ns) := by
  obtain ⟨key,mem,ok⟩ := h.2.1
  have hit : ws[v.length]? = some key := by simpa using mem
  have live := (List.getElem?_eq_some_iff.mp hit).1
  refine ⟨ws.take v.length,key,ws.drop (v.length+1),?_,by simp [Nat.min_eq_left (Nat.le_of_lt live)],h.1,ok,rfl⟩
  have full := (List.take_append_drop v.length ws).symm
  rwa [List.drop_eq_getElem?_toList_append,hit] at full

private def entries := [false,true].flatMap fun c => [false,true].flatMap fun d =>
  ["in","("].map fun k => Header.modifiers c d ++ [k]

private def positions (sg : Rules) (ns : Array String) (ws : List String) (k : String) :=
  ws.zipIdx.filterMap fun (w,i) => if Spells sg ns w k then some i else none

private def marksAt (first : Nat) (entry : List String) (ok err i : Nat) :=
  if i == ok then some "ok" else if i == err then some "err" else entry[i - first]?

/-- The signature starts after the name. The selected outline fixes
    the modifier order and the relative positions of the exit masks. -/
def WithContract (sg : Rules) (ns : Array String) (ws : List String) (kind : String) (p : List String → Prop) :=
  ∃ v ∈ visibility, Introduces sg ns ws v kind ∧
    let base := heading ns ws v kind
    let first := v.length + 2
    p base ∨ ∃ entry ∈ entries, (∀ q ∈ (ws.drop first).zip entry, Spells sg ns q.1 q.2) ∧
      ∃ ok ∈ positions sg ns ws "ok", first + entry.length ≤ ok ∧
      ∃ err ∈ positions sg ns ws "err", ok < err ∧
        p (project sg ns ws base first (marksAt first entry ok err))

def withContract (sg ns ws kind p) (read : DecidablePred p) :
    Decidable (WithContract sg ns ws kind p) := by
  letI := read
  unfold WithContract
  dsimp only
  infer_instance

theorem WithContract.origin (h : WithContract sg ns ws kind p) :
    ∃ v actual, Introduces sg ns ws v kind ∧
      WordOrigins sg ns ws (heading ns ws v kind) (v.length+2) actual ∧ p actual := by
  obtain ⟨v,_,intro_,out⟩ := h
  cases out with
  | inl direct => exact ⟨v,_,intro_,⟨rfl,fun _ => .inl rfl⟩,direct⟩
  | inr marked =>
    obtain ⟨entry,_,_,ok,_,_,err,_,_,read⟩ := marked
    exact ⟨v,_,intro_,projected ..,read⟩

/-- A procedure body supplies the same Core instructions whether its
    inputs come from a physical contract or a Surface role header. -/
def Procedure (sg cg : Rules) (path : String) (ns : Array String) (hd : String) (ys : List String) :=
  let rows := instructions sg cg ns true ys
  WithContract sg ns (words false hd) "proc" (fun head => Ebnf.StorageProc.Block cg head rows) ∨
    Grammar.Sentence sg "core-binding" path hd (.mixed (some ns)) ∧ Ebnf.StorageProc.Contents cg rows

def procedure (c : Grammar.Closed sg) (r : Ebnf.Reference md) (path ns hd ys) :
    Decidable (Procedure sg r.rules path ns hd ys) := by
  unfold Procedure
  letI := withContract sg ns (words false hd) "proc"
    (fun head => Ebnf.StorageProc.Block r.rules head (instructions sg r.rules ns true ys))
    (fun _ => decidable_of_iff _ r.procedureRules.block_iff)
  letI := sentence c "core-binding" path hd (.mixed (some ns))
  infer_instance

/-- The Core derivation uses formal names. The prepared grammar checks
    the actual keywords and slots after selection. -/
def Frame (sg cg : Rules) (path : String) (ns : Array String) (p : Part) :=
  (active false p.tail = [] ∧ WithContract sg ns (words false p.head) "method" (Method cg)) ∨
    Ended false p.tail (Procedure sg cg path ns p.head) (Closes sg ns)

def frame (c : Grammar.Closed sg) (r : Ebnf.Reference md) (path ns p) :
    Decidable (Frame sg r.rules path ns p) :=
  letI := withContract sg ns (words false p.head) "method" (Method r.rules) (method r)
  letI := ended false p.tail _ (procedure c r path ns p.head) (Closes sg ns)
  inferInstanceAs (Decidable ((_ ∧ _) ∨ _))

end ViveProofs.CoreSyntax.Composition.Template
