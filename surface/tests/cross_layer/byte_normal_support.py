"""Clean normal-byte campaigns with frozen files and complete command receipts."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.retained_evidence.core_source import matches_fixture
from surface.tests.native import request
from surface.tests.cross_layer.processes import run_process

FAMILY = ROOT / 'surface/tests/libraries/borrowed-bytes'
HERE = FAMILY / 'admission'
CORE = ROOT / 'core/.lake/build/bin'
MODES = {'O0': ['-O0'], 'O2': ['-O2'], 'sanitized': [
    '-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer']}


class NormalByteRun:
    def __init__(self, route):
        parser = argparse.ArgumentParser(description=route)
        parser.add_argument('--lake', type=Path, required=True)
        parser.add_argument('--core-tools-built-from', required=True)
        parser.add_argument('--contract-freeze', required=True)
        parser.add_argument('--candidate-freeze', required=True)
        parser.add_argument('--identity-freeze', required=True)
        parser.add_argument('--runtime-freeze', required=True)
        parser.add_argument('--host-freeze', required=True)
        parser.add_argument('--artifacts', type=Path, required=True)
        args = parser.parse_args()
        self.out, self.lake = args.artifacts.resolve(), args.lake.absolute()
        self.out.mkdir(parents=True, exist_ok=False)
        self.paths = ['core', 'surface/tests/native.py', 'surface/tools', 'surface/tests/cross_layer', str(FAMILY.relative_to(ROOT))]
        self.pin = self.git('rev-parse', 'HEAD')
        self.unchanged()
        default = request('check', path='<source>', source='module bytes;pub run(view b:Bytes)->Bool{return true;}')
        assert default['profile'] == 'scalar-0-readonly-bytes'
        built = self.git('rev-parse', args.core_tools_built_from)
        assert not self.git('diff', built, self.pin, '--', 'core')
        freezes = {}
        groups = [(args.contract_freeze, ['normal-tools.json']), (args.candidate_freeze, ['candidate.json']),
            (args.identity_freeze, ['candidate-corrections.json', 'resource-identity.json', 'resource-identity.vive',
                                    'resource-identity-provider.vive']),
            (args.runtime_freeze, ['candidate-runtime.json']),
            (args.host_freeze, ['host/cases.json', 'host/source.vive', 'host/provider.vive', 'host/leaf.vive', 'host/provider.c'])]
        for revision, files in groups:
            revision = self.git('rev-parse', revision)
            for name in files:
                path = HERE / name
                captured = subprocess.check_output(
                    ['git', 'show', revision + ':' + str(path.relative_to(ROOT))], cwd=ROOT)
                assert matches_fixture(path, captured), name
                freezes[name] = revision
        self.corpus = json.loads((HERE / 'candidate.json').read_text())
        self.correction = json.loads((HERE / 'candidate-corrections.json').read_text())
        self.contract = json.loads((HERE / 'normal-tools.json').read_text())
        self.runtime = json.loads((HERE / 'candidate-runtime.json').read_text())
        self.host = json.loads((HERE / 'host/cases.json').read_text())
        self.data = dict(status='running', route=route, source_revision=self.pin, core_tools_built_from=built,
            freezes=freezes, source_dirty=False, normal_byte_admission=True, commands=[], cases=[])
        self.save()

    @staticmethod
    def git(*args):
        return subprocess.check_output(['git', *args], cwd=ROOT, text=True).strip()

    def unchanged(self):
        assert self.git('rev-parse', 'HEAD') == self.pin, 'HEAD changed during qualification'
        assert not self.git('status', '--porcelain', '--', *self.paths), 'guarded source changed'

    def norm(self, value):
        return str(value).replace(str(self.out), '$RUNS').replace(str(self.lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')

    def save(self):
        temp = self.out / 'report.tmp'
        temp.write_text(json.dumps(self.data, indent=2) + '\n')
        temp.replace(self.out / 'report.json')

    def run(self, label, argv, code=0, *, cwd=ROOT):
        try:
            result = run_process(argv, cwd=cwd, timeout=180, env={**os.environ,
                'ASAN_OPTIONS': 'detect_leaks=1', 'UBSAN_OPTIONS': 'halt_on_error=1'})
        except subprocess.TimeoutExpired as error:
            self.data['commands'].append(dict(label=label, argv=[self.norm(a) for a in argv], cwd=self.norm(cwd),
                outcome='timeout', stdout=self.norm(error.output or ''), stderr=self.norm(error.stderr or '')))
            self.save()
            raise
        self.data['commands'].append(dict(label=label, argv=[self.norm(a) for a in argv], cwd=self.norm(cwd),
            exit_code=result.returncode, stdout=self.norm(result.stdout), stderr=self.norm(result.stderr)))
        self.save()
        assert result.returncode == code, (label, result.stdout, result.stderr)
        assert not result.stderr if code == 0 else not result.stdout and result.stderr
        return result.stdout if code == 0 else result.stderr

    def common(self, provider):
        return [] if provider is None else ['--core-library', provider, '--core-query', 'compiled', '--lake', self.lake]

    def cli(self, label, action, source, provider=None, extra=(), code=0, *, json_reply=True):
        output = self.run(label, [ROOT / 'surface/vive', *action, source, *extra, *self.common(provider)], code)
        return json.loads(output) if json_reply else output

    def context(self, label, source, entry, provider=None, code=0):
        return json.loads(self.run(label, [sys.executable, ROOT / 'surface/tools/context.py', source,
            '--entry', entry, '--format', 'structured', *self.common(provider)], code))

    def fixture(self, row, name=None):
        directory = self.out / (name or row['id'])
        directory.mkdir()
        files = self.correction['files'] if row['id'] == self.correction['case'] else row['files']
        for relative, text in files.items():
            path = directory / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        source = directory / self.corpus['entry_file']
        source.chmod(self.contract['file_mode'])
        provider = None
        if row['provider']:
            provider = directory / 'provider.vive'
            provider.write_bytes((ROOT / self.corpus['providers'][row['provider']]).read_bytes())
        return directory, source, provider

    def host_fixture(self, name):
        directory = self.out / name
        directory.mkdir()
        for relative in ('source.vive', 'provider.vive', 'leaf.vive', 'provider.c'):
            shutil.copyfile(HERE / 'host' / relative, directory / relative)
        (directory / 'source.vive').chmod(self.contract['file_mode'])
        return directory, directory / 'source.vive', directory / 'provider.vive'

    def __enter__(self):
        return self

    def __exit__(self, kind, value, traceback):
        try:
            if kind is None:
                self.unchanged()
        except BaseException:
            self.data['status'] = 'failed'
            self.save()
            raise
        self.data['status'] = 'passed' if kind is None else 'failed'
        self.save()
        return False
