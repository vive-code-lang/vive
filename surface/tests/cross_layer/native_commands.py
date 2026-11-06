"""Rust observer commands for native bindings and pinned, source-emitter receipts."""
from pathlib import PurePath


def interface_command(argv, *, native, root='$VIVE_ROOT'):
    if not argv:
        return argv
    executable = str(argv[0])
    if executable.endswith('/core/tools/rust_host.py'):
        if native:
            return argv
        # Archived receipts are replayed against their recorded Core checkout.
        return [str(PurePath(executable).parents[1] / '.lake/build/bin/nativeRust'), *argv[1:]]
    if native and '--edition=2021' in argv and '-o' in argv:
        return [argv[0], '-L', f'native={root}/core/.lake/build/rust-host', *argv[1:]]
    return argv
