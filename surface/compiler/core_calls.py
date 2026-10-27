"""Bounded word-call plans from checked Core declarations, not a second checker."""
from dataclasses import dataclass
import os
from pathlib import Path


@dataclass(frozen=True)
class WordCall:
    procedure: str
    inputs: tuple
    formals: tuple
    success: str | None
    error: str | None
    occupancy: tuple
    constants: tuple


class CoreLibrary:
    def __init__(self, path, interface, output_directory=None):
        self.path = Path(path).resolve(strict=True)
        # Core source import paths are single tokens ending in .vive.
        if self.path.suffix != '.vive' or any(c.isspace() or c in '#"' for c in str(self.path)):
            raise ValueError('Core library path must be a single unquoted .vive import token')
        self.interface = interface
        self.names = {p['name'] for p in interface['procedures']}
        self.import_path = os.path.relpath(self.path, output_directory or Path.cwd())
        if any(c.isspace() or c in '#"' for c in self.import_path):
            raise ValueError('output location cannot produce a single-token Core library import')

    def bind(self, name, parameters, singletons=(None, None)):
        proc = next((p for p in self.interface['procedures'] if p['name'] == name), None)
        if proc is None:
            raise ValueError(f'{name}: no public Core procedure with this name')
        if name == 'surface_export':
            raise ValueError('surface_export is reserved for the generated entry')
        if any(proc[k] for k in ('params', 'keyParams', 'orderParams')):
            raise ValueError(f'{name}: generic Core calls require a separate profile')
        formals = proc['formals']
        if any(f['ty'] != {'kind': 'word'} or f['loanFrom'] is not None for f in formals):
            raise ValueError(f'{name}: only ordinary word formals are admitted')
        live = [f for f in formals if f['entry']]
        if set(parameters) != {f['name'] for f in live} or len(parameters) != len(live):
            raise ValueError(f'{name}: input names must match the live Core formals exactly')
        if any(not f['ok'] or not f['err'] for f in live):
            raise ValueError(f'{name}: each input word must remain present on both exits')
        vacant = [f for f in formals if not f['entry']]
        good = [f for f in vacant if f['ok']]
        bad = [f for f in vacant if f['err']]
        if (len(good) > 1 or len(bad) > 1 or
            any(not group and singleton is None for group, singleton in zip((good, bad), singletons)) or
            any(not f['ok'] and not f['err'] for f in vacant)):
            raise ValueError(f'{name}: each exit needs one unambiguous output word or an explicit singleton payload')
        return WordCall(name, tuple(parameters), tuple(f['name'] for f in formals),
                        good[0]['name'] if good else None, bad[0]['name'] if bad else None,
                        tuple((f['entry'], f['ok'], f['err']) for f in formals),
                        tuple(None if group else constant for group, constant in zip((good, bad), singletons)))
