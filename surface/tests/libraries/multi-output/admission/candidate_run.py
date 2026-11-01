"""Test-only execution/receipt mechanics; expected behavior stays in literals."""
import argparse
import json
import os
from pathlib import Path
import stat
import subprocess

from surface.tests.cross_layer.processes import run_process
from .candidate_sources import read

ROOT = Path(__file__).resolve().parents[5]
CORE = ROOT / 'core/.lake/build/bin'


class CandidateRun:
    def __init__(self, route, description):
        parser = argparse.ArgumentParser(description=description)
        parser.add_argument('--lake', type=Path, required=True)
        parser.add_argument('--core-tools-built-from', required=True)
        parser.add_argument('--artifacts', type=Path, required=True)
        args = parser.parse_args()
        self.lake, self.out = args.lake.absolute(), args.artifacts.resolve()
        self.out.mkdir(parents=True, exist_ok=False)
        self.guarded = ['core', 'surface/compiler', 'surface/tools', 'surface/tests/cross_layer',
                        'surface/tests/libraries/multi-output/admission']
        pin, built = self.git('rev-parse', 'HEAD'), self.git('rev-parse', args.core_tools_built_from)
        assert not self.dirty() and not self.git('diff', built, pin, '--', 'core')
        self.corpus = read()
        self.data = dict(status='running', route=route, source_revision=pin, core_tools_built_from=built,
            source_dirty=False, base_contract_freeze='fb5e040c', source_profile_freeze='704f8194',
            source_profile=self.corpus['source_profile'], normal_loader_candidate=True, qualified_release=False,
            source_comment_profile=self.corpus['source_comment_profile'],
            source_comment_profile_freeze='1096fa7b',
            source_diagnostic_profile=self.corpus['source_diagnostic_profile'],
            commands=[], cases=[], artifacts=[], scope=description)

    @staticmethod
    def git(*args):
        return subprocess.check_output(['git', *args], cwd=ROOT, text=True).strip()

    def dirty(self):
        return self.git('status', '--porcelain', '--', *self.guarded)

    def norm(self, value):
        return str(value).replace(str(self.out), '$RUNS').replace(str(self.lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')

    def save(self, stage, label=''):
        temporary = self.out / 'report.tmp'
        temporary.write_text(json.dumps(self.data, indent=2) + '\n')
        temporary.replace(self.out / 'report.json')
        temporary = self.out / 'progress.tmp'
        summary = {k: v for k, v in self.data.items() if k not in ('commands', 'cases', 'artifacts', 'scope')}
        summary.update(stage=stage, last_label=label, commands=len(self.data['commands']), cases=len(self.data['cases']))
        temporary.write_text(json.dumps(summary, indent=2) + '\n')
        temporary.replace(self.out / 'progress.json')

    def run(self, label, argv, code=0, *, cwd=ROOT, stdin=None, c_output=False):
        try:
            result = run_process(argv, cwd=cwd, stdin=stdin, timeout=180,
                env={**os.environ, 'ASAN_OPTIONS': 'detect_leaks=1', 'UBSAN_OPTIONS': 'halt_on_error=1'})
        except subprocess.TimeoutExpired as error:
            self.data['commands'].append(dict(label=label, argv=[self.norm(a) for a in argv], outcome='timeout',
                partial_stdout=self.norm(error.stdout or ''), partial_stderr=self.norm(error.stderr or '')))
            self.save('timeout', label)
            raise
        row = dict(label=label, argv=[self.norm(a) for a in argv], cwd=self.norm(cwd), exit_code=result.returncode,
                   stderr=self.norm(result.stderr))
        row.update(stdout_bytes=len(result.stdout.encode())) if c_output else row.update(stdout=self.norm(result.stdout))
        if stdin is not None:
            row['stdin'] = stdin
        self.data['commands'].append(row)
        self.save('command', label)
        assert result.returncode == code and 'Traceback' not in result.stderr, (label, result.stdout, result.stderr)
        assert not (result.stderr if code == 0 else result.stdout)
        return result.stdout if c_output else self.norm(result.stdout if code == 0 else result.stderr)

    def common(self, provider):
        return ['--core-library', provider, '--core-query', 'compiled', '--lake', self.lake]

    def cli(self, label, operation, source, provider, options=(), code=0, *, json_reply=True):
        argv = [ROOT / 'surface/vive', *operation, source, *options, *self.common(provider)]
        reply = self.run(label, argv, code)
        return json.loads(reply) if json_reply else reply

    def fixture(self, order, name):
        directory = self.out / order / name
        directory.mkdir(parents=True, exist_ok=False)
        for path, text in self.corpus['files'].items():
            (directory / path).write_text(text)
        source, provider = directory / 'source.vive', directory / 'provider.vive'
        source.write_text(self.corpus['sources'][order])
        source.chmod(0o640)
        return directory, source, provider

    def inspect(self, label, source, provider):
        reply = self.cli(label, ['edit', 'inspect'], source, provider, ['--entry', 'run'])
        assert reply['validation'] == 'surface-check-passed' and reply['core_admission'] == 'not-run'
        assert reply['revision_scope'] == 'surface-source-graph-and-core-provider-closure'
        return reply

    def unchanged(self, source, original, directory):
        assert source.read_text() == original and stat.S_IMODE(source.stat().st_mode) == 0o640
        assert not list(directory.rglob('.*.edit-*'))

    def __enter__(self):
        self.save('starting')
        return self

    def __exit__(self, kind, error, traceback):
        if kind is not None:
            self.data['status'] = 'failed'
            self.save('failed')
            return False
        try:
            assert self.git('rev-parse', 'HEAD') == self.data['source_revision'] and not self.dirty()
            self.data['status'] = 'passed'
            self.save('complete')
        except BaseException:
            self.data['status'] = 'failed'
            self.save('failed')
            raise
        return False
