-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Environment
import Vive.Core.Result

/-! The value declarations of a resolved unit, identified by
    their names and type expressions. A framed procedure may
    also introduce a physical Word domain. The projection
    contains the information needed to form the value tables. -/
namespace ViveProofs.Effects.Environment.Declarations
open Vive.Surface
open Vive.Core.Result (bind_ok)

def erase (env : TypeEnv) := {env with signatures := {}, contextualPositions := true}

def syntaxType : TypeRef → Ty
  | .named n => .named n.text
  | .host n => .host n.text
  | .result a b => .result (.named a.text) (.named b.text)

def resolve (env : TypeEnv) : Ty → Ty
  | .named n => env.asType n
  | .result a b => .result (resolve env a) (resolve env b)
  | t => t

theorem written (e : TypeEnv) (r) : resolve (erase e) (syntaxType r) = e.resolve r := by cases r <;> rfl

inductive Value where
  | domain (name : String) (low high : Int)
  | resource (name : String) (finalizer : Option String)
  | record (name : String) (fields : Array (String × Ty))
  | sum (name : String) (variants : Array (String × Array Ty))

def value (d : Decl) : Option Value :=
  let n := d.name.text
  match d.value with
  | .domain low high => some (.domain n low high)
  | .resource t => some (.resource n (t.map Token.text))
  | .record fs => some (.record n (fs.map fun (f,r) => (f.text,syntaxType r)))
  | .sum vs => some (.sum n (vs.map fun (t,rs) => (t.text,rs.map syntaxType)))
  | _ => none

def physical (d : Decl) :=
  match d.value with
  | .function {body := .framed .., result := some (.named n),..} => some n.text
  | _ => none

structure Group where
  values : List Value
  frames : List String

def group (src : String × ParsedModule) : Group :=
  ⟨src.2.declarations.toList.filterMap value,src.2.declarations.toList.filterMap physical⟩

def groups (us : Array (String × ParsedModule)) := us.toList.map group

def declare (e : TypeEnv) : Value → TypeEnv
  | .domain n lo hi => {e with domains := e.domains.insert n ⟨lo,hi⟩}
  | .resource n ty => {e with resources := e.resources.insert n ty}
  | .record n _ => {e with records := e.records.insert n #[]}
  | .sum n _ => {e with sums := e.sums.insert n #[]}

def word (e : TypeEnv) (n : String) : TypeEnv :=
  if e.domains.contains n then e else {e with domains := e.domains.insert "Word" ⟨0,UInt64.size-1⟩}

def install (e : TypeEnv) : Value → TypeEnv
  | .record n fs => {e with records := e.records.insert n (fs.map fun (f,r) => (f,resolve e r))}
  | .sum n vs => {e with sums := e.sums.insert n (vs.map fun (t,rs) => (t,rs.map (resolve e)))}
  | _ => e

def announce (env : TypeEnv) (g : Group) := g.values.foldl declare env
def fill (env : TypeEnv) (g : Group) := g.values.foldl install (g.frames.foldl word env)

def populate (env : TypeEnv) (gs : List Group) := gs.foldl fill (gs.foldl announce (erase env))

end ViveProofs.Effects.Environment.Declarations
