"""Check an actual no-input owning factory's defining-module authority."""
import argparse
import importlib.util
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PROVIDER = ROOT/'surface/tests/resources/buffered-writer/uncertainty/provider.vive'

FACTORY = '''
proc make_state in state?:WriteState ok state err -
  locals owner:Clean data:word
  call open_writer owner data -> opened refused
opened:
  drop data
  inject state Cleaned owner
  return ok
refused:
  drop data
  return err
end
'''


def require(value, message):
    if not value:
        raise ValueError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--revision', required=True)
    parser.add_argument('--lake', type=Path, required=True)
    args = parser.parse_args()
    if not args.output.is_absolute():
        parser.error('--output must be an absolute fresh directory')
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    report = dict(status='running', commands=[])
    code = 1

    def save():
        (out/'report.json').write_text(json.dumps(report, indent=2)+'\n')

    def git(*argv):
        return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()

    try:
        revision = git('rev-parse', 'HEAD')
        require(revision == git('rev-parse', args.revision), 'HEAD differs')
        require(args.lake.is_absolute() and args.lake.is_file(), 'absolute Lake required')
        tools = ROOT/'core/.lake/build/bin'
        binaries = [tools/name for name in ('vive', 'declarations', 'surfaceCompiler')]
        stats = {str(p): (p.stat().st_size, p.stat().st_mtime_ns) for p in binaries}
        report.update(revision=revision, scope='Actual Core checked no-input owning factory; defining-module Source-only API accepted, importing prototype refused. No execution, native ABI, complete edit transaction or cost claim.',
                      build='Prebuilt tools; HEAD and tool size/mtime stability, not full build provenance.')

        def guard():
            require(git('rev-parse', 'HEAD') == revision, 'HEAD changed')
            require(all((Path(p).stat().st_size, Path(p).stat().st_mtime_ns) == v
                        for p, v in stats.items()), 'tool changed')

        def run(label, argv, expected):
            guard()
            command = list(map(str, argv))
            result = subprocess.run(command, cwd=ROOT, capture_output=True,
                                    text=True, timeout=600)
            report['commands'].append(dict(label=label, argv=command,
                exit=result.returncode, stdout=result.stdout, stderr=result.stderr))
            save()
            require(result.returncode == expected,
                    label+': unexpected exit '+str(result.returncode))
            guard()
            return result

        spec = importlib.util.spec_from_file_location('public_contract_sources', HERE/'sources.py')
        packet = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(packet)
        provider = out/'provider.vive'
        provider.write_text(PROVIDER.read_text()+FACTORY)
        run('checked-Core-factory', [tools/'vive', 'check', provider], 0)
        snapshot = json.loads(run('checked-provider-snapshot',
            [tools/'declarations', '--snapshot', provider], 0).stdout)
        (out/'snapshot.json').write_text(json.dumps(snapshot, indent=2)+'\n')
        entry = packet.materialize(out, contract=packet.CONTRACT+
            '\npub make_state()->WriteState = make_state;\n')
        common = ['--core-library', provider, '--core-query', 'compiled', '--lake', args.lake]
        api = json.loads(run('defining-module-factory-api', [ROOT/'surface/vive',
            'api', out/'writer_contract.vive', '--entry', 'make_state', *common], 0).stdout)
        require(api['functions']['make_state'] == dict(parameters=[],
            result='writer_contract.WriteState', surface_only=True), 'factory Source API differs')
        entry.write_text(packet.client_source()+'\nforge()->w.WriteState = make_state;\n')
        refused = run('importing-module-binding-refused', [ROOT/'surface/vive',
            'api', entry, '--entry', 'run', *common], 2)
        require('S_VISIBILITY' in refused.stderr and
            'only writer_contract may bind Core operations' in refused.stderr,
            'unrelated authority refusal')
        report.update(status='passed', api=api)
        code = 0
    except Exception as error:
        report.update(status='failed', failure=str(error))
    save()
    (out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({k: report.get(k) for k in ('status', 'failure', 'scope')}))
    return code


if __name__ == '__main__':
    raise SystemExit(main())
