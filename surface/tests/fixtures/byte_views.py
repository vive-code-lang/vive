"""Independent byte-view provider projections for Surface component tests."""
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch

from surface.tests.fixtures.frames import procedure
from surface.tests.native import Provider, check
from surface.tools.native_frontend import BINARY

HELPERS = Path(__file__).resolve().parents[1] / 'libraries/borrowed-bytes/helpers'


def _formal(name, kind, entry, ok, err):
    return dict(name=name, ty={'kind': kind}, entry=entry, ok=ok, err=err)


def probe_interface():
    return dict(nominals=[], procedures=[procedure('probe', [
        _formal('input', 'bytes', True, True, True),
        _formal('first', 'word', True, False, False),
        _formal('last', 'word', True, False, False),
        _formal('value', 'word', False, True, True),
    ])])


def readonly_interface():
    return dict(nominals=[], procedures=[
        procedure(name, [_formal('input', 'bytes', True, True, True),
                         _formal('value', 'word', False, True, False)])
        for name in ('read_first', 'read_size')])


def mutable_interface():
    def operation(name, *args):
        return procedure(name, [
            _formal('input', 'mutbytes', True, True, True),
            *(_formal(n, 'word', True, True, True) for n in args),
            _formal('result', 'word', False, True, True),
        ])

    return dict(nominals=[], procedures=[
        operation('byte_length'), operation('load_byte', 'index'),
        operation('store_byte', 'index', 'value'), operation('write_then_refuse', 'index', 'value')])


def checked_bytes(source, *, normal=True, ordering=False):
    data = probe_interface() if ordering else readonly_interface()
    if ordering and 'stamp(' in source:
        data['procedures'].append(procedure('stamp', [
            _formal('value', 'word', True, False, False),
            _formal('result', 'word', False, True, True),
        ]))
    library = Provider(HELPERS / 'provider.vive', data, experimental_word_outcomes=True,
                       source_byte_bindings=normal, experimental_byte_views=not normal)
    return check(source, library, source_profile='readonly-bytes' if normal else 'control')


class SourceOnlyBytes(unittest.TestCase):
    def setUp(self):
        original = subprocess.Popen

        def guarded(argv, *args, **kwargs):
            if argv not in (['git', 'hash-object', '--no-filters', '--stdin'], [str(BINARY), 'serve']):
                raise AssertionError('Source-only non-Git process')
            return original(argv, *args, **kwargs)

        self.enterContext(patch.object(subprocess, 'Popen', side_effect=guarded))
        self.enterContext(patch('surface.tools.core_interface.read_projection',
                                side_effect=AssertionError('Source-only provider query')))
