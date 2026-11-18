"""Warm private-call graph admission invalidation; prepare unless --execute.

Literal caller/header/body mutations are frozen with the packet. No program,
native, token or performance execution is part of this cache-only receiver.
"""
from pathlib import Path
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent))
import _packet as packet


def main():
    revision,frozen=packet.option()
    cache=packet.engine('cache')
    return cache.main(here=packet.HERE,packet=revision,
        make_versions=packet.versions,make_steps=packet.steps,
        extra_inputs=(Path(__file__).resolve(),Path(packet.__file__),*packet.references()),
        extra_frozen=frozen)


if __name__=='__main__':raise SystemExit(main())
