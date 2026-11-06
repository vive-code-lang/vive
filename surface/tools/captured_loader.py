"""Internal one-shot captured-source worker; no public facts or edit authority.

Invoke with Python -I -S -B and three JSON paths: profile, bundle, request.
The launcher/interpreter/stdlib remain trusted; this is not a Python sandbox.
"""
import base64
import binascii
import contextlib
import hashlib
import importlib.machinery
import importlib.util
import io
import json
from pathlib import Path
import re
import sys
from types import MappingProxyType

MAX_MEMBERS = 64
MAX_MEMBER_BYTES = 256 * 1024
MAX_SOURCE_BYTES = 2 * 1024 * 1024
MAX_PROFILE_BYTES = 64 * 1024
MAX_BUNDLE_BYTES = 3 * 1024 * 1024
MAX_REQUEST_BYTES = 256 * 1024
MAX_REPLY_BYTES = 16 * 1024
_NAME = re.compile(r'surface(?:\.[A-Za-z_][A-Za-z_0-9]*)*\Z')
_BLOB = re.compile(r'[0-9a-f]{40}\Z')
_started = False


class Unavailable(ValueError):
    def __init__(self, reason):
        self.reason = reason
        super().__init__(reason)


def refuse(reason):
    raise Unavailable(reason)


def git_blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode('ascii') + b'\0' + data).hexdigest()


def _pairs(rows):
    result = {}
    for key, value in rows:
        if key in result:
            refuse('duplicate-key')
        result[key] = value
    return result


def read_json(path, limit):
    with Path(path).open('rb') as stream:
        raw = stream.read(limit + 1)
    if len(raw) > limit:
        refuse('input-budget')
    return json.loads(raw.decode('utf-8'), object_pairs_hook=_pairs,
                      parse_constant=lambda _: refuse('invalid-json'))


def _keys(value, keys):
    if type(value) is not dict or set(value) != set(keys):
        refuse('invalid-profile')


def _name(value):
    if not isinstance(value, str) or not _NAME.fullmatch(value):
        refuse('invalid-module')
    return value


def prepare(profile, bundle):
    """Validate the complete reviewed mapping before any captured code executes."""
    _keys(profile, ('schema', 'namespaces', 'members', 'entrypoint'))
    if profile['schema'] != 'vive-captured-profile/1':
        refuse('invalid-profile')
    rows, namespaces = profile['members'], profile['namespaces']
    if (type(rows) is not list or not rows or len(rows) > MAX_MEMBERS
            or type(namespaces) is not list or len(namespaces) > MAX_MEMBERS):
        refuse('member-budget')
    packages, members, paths = set(), {}, set()
    for name in namespaces:
        name = _name(name)
        if name in packages:
            refuse('duplicate-module')
        packages.add(name)
    for row in rows:
        _keys(row, ('module', 'path', 'package', 'blob'))
        name = _name(row['module'])
        if name in members or name in packages:
            refuse('duplicate-module')
        if type(row['package']) is not bool:
            refuse('invalid-profile')
        expected = name.replace('.', '/') + ('/__init__.py' if row['package'] else '.py')
        if row['path'] != expected or expected in paths:
            refuse('invalid-path')
        if not isinstance(row['blob'], str) or not _BLOB.fullmatch(row['blob']):
            refuse('invalid-blob')
        paths.add(expected)
        members[name] = dict(row)
    packages.update(name for name, row in members.items() if row['package'])
    for name in (*namespaces, *members):
        if '.' in name and name.rpartition('.')[0] not in packages:
            refuse('missing-parent')
    entry = _name(profile['entrypoint'])
    if entry not in members or members[entry]['package']:
        refuse('invalid-entrypoint')
    _keys(bundle, ('schema', 'members'))
    if bundle['schema'] != 'vive-captured-bundle/1' or type(bundle['members']) is not list:
        refuse('invalid-bundle')
    if len(bundle['members']) != len(members):
        refuse('member-mismatch')
    sources, total = {}, 0
    for row in bundle['members']:
        _keys(row, ('module', 'source_b64'))
        name = _name(row['module'])
        if name in sources:
            refuse('duplicate-module')
        if name not in members:
            refuse('member-mismatch')
        encoded = row['source_b64']
        if not isinstance(encoded, str) or len(encoded) > 4 * ((MAX_MEMBER_BYTES + 2) // 3):
            refuse('source-budget')
        try:
            source = base64.b64decode(encoded, validate=True)
            source.decode('utf-8')
        except (ValueError, UnicodeError, binascii.Error):
            refuse('invalid-source')
        total += len(source)
        if len(source) > MAX_MEMBER_BYTES or total > MAX_SOURCE_BYTES:
            refuse('source-budget')
        if git_blob(source) != members[name]['blob']:
            refuse('blob-mismatch')
        sources[name] = source
    canonical = json.dumps(profile, sort_keys=True, separators=(',', ':'),
                           ensure_ascii=True).encode('ascii')
    identity = git_blob(canonical)
    return CapturedImporter(identity, members, sources, tuple(namespaces)), entry


class CapturedImporter:
    def __init__(self, identity, members, sources, namespaces):
        self.identity = identity
        self.members = MappingProxyType({name: MappingProxyType(row) for name, row in members.items()})
        self.sources = MappingProxyType(sources)
        self.namespaces = namespaces
        self.executed = set()

    def origin(self, name):
        path = self.members[name]['path'] if name in self.members else name.replace('.', '/') + '/'
        return 'vive-captured://' + self.identity + '/' + path

    def find_spec(self, fullname, path=None, target=None):
        if fullname != 'surface' and not fullname.startswith('surface.'):
            return None
        if fullname not in self.members and fullname not in self.namespaces:
            refuse('undeclared-import')
        if target is not None:
            refuse('reused-module')
        package = fullname in self.namespaces or self.members[fullname]['package']
        spec = importlib.util.spec_from_loader(fullname, self, is_package=package)
        spec.origin = self.origin(fullname)
        if package:
            spec.submodule_search_locations = [spec.origin]
        return spec

    def create_module(self, spec):
        return None

    def exec_module(self, module):
        name = module.__name__
        if name in self.executed:
            refuse('reused-module')
        self.executed.add(name)
        if name in self.namespaces:
            return
        module.__file__ = self.origin(name)
        code = compile(self.sources[name], module.__file__, 'exec',
                       dont_inherit=True, optimize=sys.flags.optimize)
        exec(code, module.__dict__)


class _NoOutput(io.TextIOBase):
    def write(self, text):
        if text:
            refuse('unexpected-output')
        return len(text)


def run(profile, bundle, request):
    global _started
    if _started or any(name == 'surface' or name.startswith('surface.') for name in sys.modules):
        refuse('reused-worker')
    _started = True
    if (sys.implementation.name != 'cpython' or not sys.flags.isolated
            or not sys.flags.no_site or not sys.flags.dont_write_bytecode
            or sys.flags.optimize not in (0, 1)):
        refuse('unsupported-runtime')
    if sys.meta_path != [importlib.machinery.BuiltinImporter,
                         importlib.machinery.FrozenImporter,
                         importlib.machinery.PathFinder]:
        refuse('unexpected-finder')
    if type(request) is not dict:
        refuse('invalid-request')
    finder, entry = prepare(profile, bundle)
    sys.meta_path.insert(0, finder)
    with contextlib.redirect_stdout(_NoOutput()), contextlib.redirect_stderr(_NoOutput()):
        module = importlib.import_module(entry)
        result = module.run(request)
    runtime_flags = {name: getattr(sys.flags, name) for name in dir(sys.flags)
                     if not name.startswith('_') and type(getattr(sys.flags, name)) in (int, bool)}
    reply = dict(status='ok', installation=finder.identity,
                 runtime=dict(implementation=sys.implementation.name,
                              version=list(sys.version_info[:3]),
                              isolated=sys.flags.isolated, no_site=sys.flags.no_site,
                              dont_write_bytecode=sys.flags.dont_write_bytecode,
                              optimize=sys.flags.optimize, flags=runtime_flags,
                              xoptions=dict(sys._xoptions), import_paths=list(sys.path),
                              warnoptions=list(sys.warnoptions),
                              filesystem_encoding=sys.getfilesystemencoding()),
                 configured_members=len(finder.members),
                 loaded_members=sorted(name for name in finder.executed if name in finder.members),
                 result=result)
    wire = json.dumps(reply, sort_keys=True, separators=(',', ':'), ensure_ascii=False,
                      allow_nan=False).encode('utf-8')
    if len(wire) + 1 > MAX_REPLY_BYTES:  # main appends one framing LF
        refuse('reply-budget')
    return wire


def main():
    try:
        if len(sys.argv) != 4:
            refuse('invalid-request')
        profile = read_json(sys.argv[1], MAX_PROFILE_BYTES)
        bundle = read_json(sys.argv[2], MAX_BUNDLE_BYTES)
        request = read_json(sys.argv[3], MAX_REQUEST_BYTES)
        wire = run(profile, bundle, request)
    except Unavailable as error:
        wire = json.dumps(dict(status='unavailable', reason=error.reason)).encode('ascii')
        status = 2
    except Exception:
        wire = b'{"status":"unavailable","reason":"worker-failed"}'
        status = 2
    else:
        status = 0
    sys.stdout.buffer.write(wire + b'\n')
    return status


if __name__ == '__main__':
    raise SystemExit(main())
