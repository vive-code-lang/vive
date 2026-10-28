"""Typecheck real owning bindings with a keyword method and shadowing owners."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

core = Path(__file__).resolve().parents[2]
compiler = Path(sys.argv[1]).resolve() if sys.argv[1:] else core/'.lake/build/bin/nativeOwn'
source = core/'spec/examples/owning-floating.vive'
with tempfile.TemporaryDirectory() as temp:
    tmp = Path(temp)
    metadata = tmp/'metadata'
    metadata.write_text('')
    for owner, result in [('Call', 'Call_'), ('u64', 'Call')]:
        config = tmp/'names.api'
        config.write_text(f'type {owner} holder_identity value\nmethod {owner} match bit_transport -\n')
        out = tmp/owner
        subprocess.run([compiler, source, config, metadata, out], check=True)
        geometry = out/'geometry'
        subprocess.run([os.environ.get('CC', 'cc'), '-std=c11', '-I', core/'runtime',
                        out/'geometry.c', '-o', geometry], check=True)
        values = out/'geometry.txt'
        values.write_bytes(subprocess.check_output([geometry]))
        api = out/'api.rs'
        subprocess.run([sys.executable, core/'tools/host_owned/render_rust.py', '--thread-neutral-provider',
                        out/'manifest.json', values, api], check=True)
        caller = out/'client.rs'
        caller.write_text(f'mod api {{ include!("api.rs"); }}\n'
                          f'pub fn read(x: u64) -> u64 {{ match api::{owner}::r#match(x) {{ '
                          f'api::{result}::Success((_, value)) => value, _ => panic!("refusal") }} }}\n')
        subprocess.run([os.environ.get('RUSTC', 'rustc'), '--edition=2024', '--crate-type=lib',
                        '--emit=metadata', caller, '-o', out/'client.rmeta'], check=True)
