# Pre-implementation shift diagnostic adoption

Root adopts the twelve proposed codes in CASES9182ab689 before implementation:
unanchored arithmetic/private literal-only counts S_INFERENCE; Bool and nominal
mismatch S_TYPE; both-constant invalid count/loss/selected/intermediate value
S_CONSTANT; a direct count literal aboveU S_UNSUPPORTED. Dynamic data with a
valid-transport literal64/U remains admitted and traps after evaluation.

The old bitwise CASES idD01-shift-remains-deferred keeps its S_SYNTAX forecast.
The Source regression deliberately promotes that exact n<<1 program under the
new checked shift contract; it is no longer a syntax refusal. D02 complement
and all other bitwise refusals remain unchanged. No original math or callback
answer is rewritten. Count/Bytes separator and prefix AST controls are Source-only,
not extra histories in the independent24math/sixhost runtime corpus.
