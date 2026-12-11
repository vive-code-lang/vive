-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Token

/-! Located provider calls and their ordinary continuations. -/
namespace Vive.Surface.Operations

/-- An operation call consumes the checked entry and chooses one of two ordinary exits.
    A missing refusal body on a nested `both` call shares the successful continuation. -/
inductive Action where
  | localWord (name : Token) (value : UInt64)
  | drop (site role : Token)
  | exchange (site buffer : Token) (index : UInt64) (word : Token)
  | finish (site : Token) (outcome : Option Bool) (roles : Array (Option Token × Token))
  | call (target : Token) (args : Array (Token × Token)) (ok : Array Action)
         (err : Option (Array Action)) (both : Option Token)
  | forward (target : Token) (args : Array (Token × Token))
  deriving Repr, Inhabited

def Action.site : Action → Token
  | .localWord t _ | .drop t _ | .exchange t .. | .finish t .. | .call t .. | .forward t _ => t

inductive Form where | literal | branch | tree | lexical deriving BEq, Repr, Inhabited

def Form.profile : Form → String
  | .literal => "private-operation-forwarding"
  | .branch => "private-operation-continuation"
  | .tree => "private-nested-operation-continuation"
  | .lexical => "private-lexical-operation-continuation"

structure Input where
  name : Token
  operation : String
  formal : String
  anchor : Token
  deriving Repr, Inhabited

structure Syntax where
  name : Token
  target : Token
  literals : Array (Token × UInt64)
  extra : Array Input := #[]
  ok : Option (Array Action) := none
  err : Option (Array Action) := none
  form : Form
  deriving Repr, Inhabited

end Vive.Surface.Operations
