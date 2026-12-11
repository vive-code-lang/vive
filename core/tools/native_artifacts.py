"""Incremental checked exports for a native consumer outside a Vive package.

The compiler identifies source dependencies, lowered workers and C interfaces.
Keep equal generated files in place so an ordinary depfile-based build sees
the narrowest possible edit.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

from native_build_inputs import current, locked, publish_if_changed, remember, watched_inputs


def _export(native, directory, key, command, args, source=None, local=None, destinations=None, cwd=None):
    cwd = Path(cwd or '.').absolute()
    program = str(native)
    if '/' not in program:
        program = shutil.which(program) or program
    program = str(cwd / program)
    command = list(map(str, command))
    directory = Path(directory).absolute()
    manifest = directory / 'interfaces' / (key + '.json')
    receipt = directory / '.vive' / (key + '.export.json')
    profile = os.environ.get('VIVE_LOOP_PROFILE')
    library = os.environ.get('VIVE_LIBRARY_ROOT')
    if library is not None:
        library = os.path.realpath(cwd / library)
    destinations = destinations or {}
    args = list(map(str, args))
    recipe = [program, str(cwd), command, source, local, args, destinations, profile, library]
    with locked(manifest):
        if current(receipt, recipe):
            return json.loads(manifest.read_bytes())
        with tempfile.TemporaryDirectory(dir=directory) as temp:
            stage = Path(temp)
            interface = stage / 'interface.json'
            started = time.time_ns()
            cmd = [program, *command, '--interface', interface]
            if local:
                with (stage / local).open('wb') as output:
                    subprocess.run([*cmd, *args], stdout=output, cwd=cwd, check=True)
            else:
                subprocess.run([*cmd, source, stage, *args], cwd=cwd, check=True)

            metadata = json.loads(interface.read_bytes())
            previous = json.loads(manifest.read_bytes()) if manifest.exists() else {"exports": []}
            prior = {name for root in previous["exports"] for name in root["files"]}
            files = {}
            for root in metadata['exports']:
                names = [local] if local else root['files']
                root['files'] = [destinations.get(name, name) for name in names]
                files.update(zip(names, root['files']))
            for optional in (prior | set(destinations.values())).difference(files.values()):
                (directory / optional).unlink(missing_ok=True)
            for original, name in files.items():
                publish_if_changed(directory / name, (stage / original).read_bytes())
            publish_if_changed(manifest, json.dumps(metadata).encode() + b'\n')

        inputs = [program, *watched_inputs(metadata['sources'])]
        if profile:
            inputs.append(cwd / profile)
        products = [manifest, *(directory / name for name in files.values())]
        remember(receipt, recipe, inputs, products, started, bindings=metadata['sources'])
        return metadata


def export_many(native, source, directory, arguments, *, destinations=None, cwd=None):
    """Build PROC SYMBOL pairs (or --public-prefix PREFIX) with nativeC flags.

    destinations maps compiler file names to optional consumer-relative paths.
    The first symbol identifies an explicit group. A public group belongs
    to the requested source path and prefix, even if its first export changes.
    """
    key = arguments[1]
    if arguments[0] == '--public-prefix':
        # The group retires its old exports. Keep its identity through edits
        # and link retargeting, without colliding with other sources or symbols.
        request = os.path.join(os.path.abspath(cwd or '.'), source)
        key = 'public.' + sha256(json.dumps([key, request]).encode()).hexdigest()
    return _export(native, directory, key, ['export-many'], arguments, source=str(source),
                   destinations=destinations, cwd=cwd)


def bind_rust(native, source, directory, arguments, options=()):
    """Build borrowed Rust bindings for an ordered batch of PROC SYMBOL pairs."""
    return _export(native, directory, arguments[1], ['bind-rust', *options], arguments, source=str(source))


def export_local(native, arguments, output, *, cwd=None):
    """Materialize the export-local argument groups in one checked C include."""
    output = Path(output)
    return _export(native, output.parent, output.stem, ['export-local'], arguments, local=output.name, cwd=cwd)


def publish_header(directory, file, symbols):
    """Compose a standalone caller header from generated entry and provider declarations."""
    fragments = ((directory / f'{symbol}.abi.h').read_bytes() for symbol in symbols)
    publish_if_changed(directory / file, b'\n'.join(fragments))
