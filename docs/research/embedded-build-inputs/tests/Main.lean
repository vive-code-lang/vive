import Toy.Payload

def main : IO Unit :=
  IO.println (Toy.watched.trim ++ ":" ++ Toy.hidden.trim)
