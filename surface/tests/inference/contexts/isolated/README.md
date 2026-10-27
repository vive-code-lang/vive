# Isolated inference contexts

Each source has exactly one public entry. A second function must not accidentally
supply the private helper contract needed by the case being tested. The original
nine expression-context entries retain their frozen literal outputs; the four
additional entries cover unannotated assignment, conditional assignment, loop
assignment and reassignment of a typed parameter. All inputs are explicit literals.
Zero, upper bounds and trapped output sentinels remain checked.

Before the repair, the isolated assignment, branch and loop sources reject
S_MATCH, while renaming the tag-named helper admits them. A scalar literal gives
the ordinary type checker an unresolved numeric variable; outcome discovery
must still visit the definite assignment expression. Visiting it must not infer
an unannotated input's entry contract from a replacement value. The existing
unknown constructor-argument/declaration-order controls remain unchanged.

These are later holdouts, not part of the original 55-case freeze. Retain both
source pins and preserve the earlier native results unchanged.
