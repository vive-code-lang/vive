"""Qualify one exact private-call chain lane; targets require --execute.

Eight literal input histories repeat over three scalar accessors:24Reference and
48native observations per lane, not additional independent histories. Native
accessors succeed; their status word reports the helper's ordinary refusal.
"""
from pathlib import Path
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent))
import _packet as packet


def main():
    revision,frozen=packet.option()
    runtime=packet.engine('runtime')
    return runtime.main(here=packet.HERE,packet=revision,
        source_validation=packet.validate_sources,
        extra_inputs=(Path(__file__).resolve(),Path(packet.__file__),*packet.references()),
        extra_frozen=frozen,execute_default=False,description=__doc__,
        scope='Exact typed/default/all-hole three-node local private-call graph lanes. Same eight frozen input histories/partial-write refusal prefixes/full unsigned words;24Reference and48native accessor observations per successfully qualified lane. Default is declared word default, distinct from inference.',
        limits='Actual Core check and separate package admission precede Reference/native. Only local acyclic monomorphic physical word input inference; modes/results/exits/public/foreign/nominal/custody/generics stay explicit. No direct native helper false-output ABI, host input memory, performance/token/cost/size or universal native proof claim.')


if __name__=='__main__':raise SystemExit(main())
