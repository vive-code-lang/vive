-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Immediate
import ViveProofs.CoreSyntax.Composition.Procedure
import ViveProofs.CoreSyntax.Composition.Partition
import ViveProofs.Parser.Family.Assembly.Rebind

/-! A family can supply a physical procedure or method keyword and
    select the operations in its body. Derive supplied words over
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

private def keywordIndex (ws : List String) :=
  if ws.take 2 == ["pub","policy"] then 2 else if ws.head? == some "pub" then 1 else 0

def form (ns : Array String) : String → String :=
  let env := formals ns
  fun row => Vive.Surface.Frame.Substitution.text row env

def heading (ns : Array String) (ws : List String) (kind : String) :=
  (ws.set (keywordIndex ws) kind).map (form ns)

/-- A trailing authority clause may use literal braces. Any remaining
    header hole must have a binding, including holes in slot types. -/
def Introduces (sg : Rules) (ns : Array String) (ws : List String) (kind : String) :=
  (∃ key ∈ ws[keywordIndex ws]?.toList, key = kind ∨ Supplied sg ns key) ∧
    ∀ w ∈ Header.refusal (heading ns ws kind), w.contains '{' = false

instance : Decidable (Introduces sg ns ws kind) := by unfold Introduces; infer_instance

/-- Recover the original keyword and the words on each side of it. -/
theorem Introduces.origin (h : Introduces sg ns ws kind) :
    ∃ before key rest, ws = before ++ key :: rest ∧ (key = kind ∨ Supplied sg ns key) ∧
      heading ns ws kind = (before ++ kind :: rest).map (form ns) := by
  obtain ⟨key,mem,ok⟩ := h.1
  let i := keywordIndex ws
  have hit : ws[i]? = some key := by simpa [i] using mem
  have live : i < ws.length := (List.getElem?_eq_some_iff.mp hit).1
  refine ⟨ws.take i,key,ws.drop (i+1),?_,ok,?_⟩
  · have full := (List.take_append_drop i ws).symm
    rwa [List.drop_eq_getElem?_toList_append,hit] at full
  · unfold heading
    rw [List.set_eq_take_append_cons_drop,if_pos live]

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

/-- Ask the Core grammar for a witness to the operand shape. Only
    the instruction word is open. The block reader checks the witness. -/
private def openOpcode (parts : List String) : Grammar.Vocabulary (Option String) where
  literal key w := (w.isNone && fits parts key) || w.any (Ebnf.vocabulary.literal key)
  token kind w := w.any (Ebnf.vocabulary.token kind)

private def firstLiteral (g : Rules) : Grammar.Tree → Grammar.Rule → Option String
  | .leaf, .literal word => some word
  | .ref body, .ref name => (g.lookup name).bind (firstLiteral g body)
  | .seq l r, .seq a b => firstLiteral g l a <|> firstLiteral g r b
  | .left l, .alt a _ => firstLiteral g l a
  | .right r, .alt _ b => firstLiteral g r b
  | .some l, .optional a | .more l _, .many a => firstLiteral g l a
  | _,_ => none

private def opcode? (g : Rules) (parts : List String) (args : List String) := do
  let rule := Grammar.Rule.ref "storage-instruction"
  let tree ← Grammar.search g (openOpcode parts) rule (none :: args.map some)
  firstLiteral g tree rule

def Spells (sg : Rules) (ns : Array String) (key literal : String) :=
  key = literal ∨ Supplied sg ns key ∧ fits (spelling ns key) literal

instance : Decidable (Spells sg ns key literal) := by unfold Spells; infer_instance

def Closes (sg : Rules) (ns : Array String) : List String → Prop
  | [key] => Spells sg ns key "end"
  | _ => False

instance : DecidablePred (Closes sg ns) := fun ws => by
  unfold Closes
  split <;> infer_instance

private def member? (g : Rules) (parts args : List String) (initial : Bool) :=
  let directive := if initial then Ebnf.StorageProc.directiveHeads.find? fun key =>
      fits parts key && decide (Ebnf.StorageProc.Directive g (key::args))
    else none
  directive <|> opcode? g parts args

private def requestIndex (ws : List String) :=
  if ws.head?.any (·.endsWith ":") then 1 else 0

/-- Formalize the complete row before reading its operands. Only its
    operation, after an optional label, needs a representative. -/
def instruction (sg cg : Rules) (ns : Array String) (initial : Bool) (s : String) : List String :=
  let raw := words false s
  let ws := words false (form ns s)
  let i := requestIndex raw
  match raw[i]? with
  | none => ws
  | some key =>
    if Supplied sg ns key then
      match member? cg (spelling ns key) (ws.drop (i+1)) (initial && i == 0) with
      | some name => ws.set i name
      | none => ws
    else ws

def InstructionOrigin (sg : Rules) (ns : Array String) (s : String) (actual : List String) : Prop :=
  let raw := words false s
  let ws := words false (form ns s)
  let i := if raw.head?.any (·.endsWith ":") then 1 else 0
  actual = ws ∨
    ∃ key name, raw[i]? = some key ∧ Supplied sg ns key ∧
      actual = ws.take i ++ name :: ws.drop (i+1)

theorem instruction_origin (sg cg ns initial s) : InstructionOrigin sg ns s (instruction sg cg ns initial s) := by
  unfold InstructionOrigin instruction
  dsimp only
  split
  · exact .inl rfl
  next key selected =>
    split
    next bound =>
      split
      next name chosen =>
        rw [List.set_eq_take_append_cons_drop]
        split
        · exact .inr ⟨key,name,selected,bound,rfl⟩
        · exact .inl rfl
      · exact .inl rfl
    · exact .inl rfl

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

/-- The Core derivation uses formal names. The prepared grammar checks
    each concrete declaration emitted from an instantiation separately. -/
def Frame (sg cg : Rules) (ns : Array String) (p : Part) :=
  let ws := words false p.head
  (active false p.tail = [] ∧ Introduces sg ns ws "method" ∧ Method cg (heading ns ws "method")) ∨
    (Introduces sg ns ws "proc" ∧ Ended false p.tail (fun ys =>
      Ebnf.StorageProc.Block cg (heading ns ws "proc") (instructions sg cg ns true ys)) (Closes sg ns))

def frame (sg : Rules) (r : Ebnf.Reference md) (ns p) : Decidable (Frame sg r.rules ns p) :=
  let ws := words false p.head
  letI := method r (heading ns ws "method")
  letI := ended false p.tail (fun ys =>
    Ebnf.StorageProc.Block r.rules (heading ns ws "proc") (instructions sg r.rules ns true ys))
    (fun _ => decidable_of_iff _ r.procedureRules.block_iff) (Closes sg ns)
  inferInstanceAs (Decidable ((_ ∧ _ ∧ _) ∨ (_ ∧ _)))

end ViveProofs.CoreSyntax.Composition.Template
