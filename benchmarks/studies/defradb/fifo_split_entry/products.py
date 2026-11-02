"""Build the two original document-window component programs and their archive members."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import fifo_build

ROLES = ('previous', 'split')
FUNCTIONS = {
    'previous': {'DocQueue_push_back_window.o': {'vive_host_DocQueue_push_back_window': 272,
                  'vive_typed_DocQueue_push_back_window': 138, 'vv_p_0': 966}},
    'split': {'DocQueue_push_back_window.o': {'vive_typed_DocQueue_push_back_window': 1040},
              'DocQueue_push_back_window.raw.o': {'vive_host_DocQueue_push_back_window': 141}},
}


def prepare(args, role, component=True):
    work = args.cache / role
    product = work / 'products/cursor-window-component'
    members = work / 'component-native/window'
    if component and product.is_file():
        return product
    if not component and (members / 'libvive_doc_queue.a').is_file():
        return members
    work.mkdir(parents=True, exist_ok=True)
    patches = [HERE / 'held-source.patch']
    if role == 'split':
        patches.append(HERE / 'split-entry.patch')
    inputs = fifo_build.native_source(args.repo, work, args.lean, patches)
    if not component:
        return fifo_build.build_native(inputs, work, args.cc, component=True) / 'window'
    component, _ = fifo_build.component_sources(work, inputs / 'component')
    rustc = args.component_toolchain / 'rustc'
    cargo = args.component_toolchain / 'cargo'
    env = fifo_build.cargo_environment(args, work / 'component-target', str(rustc))
    fetch = [str(cargo), 'fetch', '--locked', '--manifest-path', str(component / 'Cargo.toml')]
    if args.offline:
        fetch.append('--offline')
    subprocess.run(fetch, cwd=component, env=env, check=True)
    fifo_build.component_product(args, work, inputs)
    receipt = work / 'products/component-build.json'
    recorded = json.loads(receipt.read_text())
    recorded['issuer_policy'] = role
    recorded['source_changes'] = [p.name for p in patches]
    receipt.write_text(json.dumps(recorded, indent=2) + '\n')
    return product


def rust_tools():
    explicit = os.environ.get('DEFRA_COMPONENT_TOOLCHAIN')
    if explicit:
        return Path(explicit)
    if shutil.which('rustup'):
        return Path(subprocess.check_output(['rustup', 'which', '--toolchain', '1.88.0', 'rustc'], text=True).strip()).parent
    return Path(shutil.which('rustc') or '/usr/bin/rustc').parent


def symbols(roots):
    rows = []
    for role, objects in FUNCTIONS.items():
        for name, expected in objects.items():
            obj = roots[role] / name
            measured = subprocess.check_output(['nm', '-S', '--radix=d', str(obj)], text=True)
            extents = {p[3]: int(p[1]) for p in map(str.split, measured.splitlines())
                       if len(p) == 4 and p[2] in ('T', 't')}
            for symbol, old in expected.items():
                rows.append(dict(role=role, object=name, symbol=symbol, bytes=extents[symbol], original_bytes=old))
    return rows
