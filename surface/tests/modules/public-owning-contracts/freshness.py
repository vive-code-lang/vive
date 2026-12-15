"""Check original/staged provider-body freshness and Source graph identity."""
import argparse
import importlib.util
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))

from surface.tests.native import Provider, load
from surface.tools import edit, provider_snapshot
from surface.tools.edit import EditError

PROVIDER = ROOT/'surface/tests/resources/buffered-writer/uncertainty/provider.vive'


def require(value, message):
    if not value:
        raise ValueError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--revision', required=True)
    # read_projection validates the pinned Lake path even with a prebuilt batch;
    # the batch below invokes declarations directly and never builds with Lake.
    parser.add_argument('--lake', type=Path, required=True)
    args = parser.parse_args()
    if not args.output.is_absolute():
        parser.error('--output must be an absolute fresh directory')
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    snapshots = out/'snapshots'
    snapshots.mkdir()
    report = dict(status='running', commands=[], observations=[], snapshots=[])
    code = 1

    def save():
        (out/'report.json').write_text(json.dumps(report, indent=2)+'\n')

    def git(*argv):
        return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()

    try:
        revision = git('rev-parse', 'HEAD')
        require(revision == git('rev-parse', args.revision), 'HEAD differs')
        require(args.lake.is_absolute() and args.lake.is_file(), 'absolute Lake required')
        declarations = ROOT/'core/.lake/build/bin/declarations'
        binaries = [declarations, ROOT/'core/.lake/build/bin/surfaceCompiler']
        stats = {str(p): (p.stat().st_size, p.stat().st_mtime_ns) for p in binaries}
        report.update(revision=revision, scope='Actual checked declaration snapshots, original/staged body mutation E_STALE and equal-API Source graph identity change. No complete edit/build transaction, native behavior or cost claim.',
                      build='Prebuilt declarations batch; no dependency build. HEAD and tool size/mtime guards do not establish full build provenance.')

        def guard():
            require(git('rev-parse', 'HEAD') == revision, 'HEAD changed')
            require(all((Path(p).stat().st_size, Path(p).stat().st_mtime_ns) == v
                        for p, v in stats.items()), 'tool changed')

        class Prebuilt:
            def read(self, executable, dependency, arguments, source):
                guard()
                require(dependency == 'declarations' and
                    Path(arguments[0]) == declarations, 'unexpected dependency query')
                command = list(map(str, arguments))
                result = subprocess.run(command, cwd=ROOT/'core',
                    capture_output=True, text=True, timeout=600)
                report['commands'].append(dict(argv=command, exit=result.returncode,
                    stdout=result.stdout, stderr=result.stderr))
                save()
                require(result.returncode == 0, 'checked projection failed')
                raw = json.loads(result.stdout)
                path = snapshots/(str(len(report['snapshots'])+1).zfill(3)+'.json')
                path.write_text(json.dumps(raw, indent=2)+'\n')
                report['snapshots'].append(dict(path=str(path), source=str(source)))
                guard()
                save()
                return raw

        opts = dict(lake=str(args.lake), engine='compiled', batch=Prebuilt())
        spec = importlib.util.spec_from_file_location('public_contract_sources', HERE/'sources.py')
        packet = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(packet)
        provider = out/'provider.vive'
        original = PROVIDER.read_text()
        provider.write_text(original)
        checked = provider_snapshot.capture(provider, **opts)
        staged = out/'stage/provider.vive'
        staged.parent.mkdir()
        staged.write_text(original)
        source = packet.materialize(out)
        baseline = load(source, Provider.for_source(provider, checked.interface))
        api = baseline.api('run')
        before_body, after_body = 'eq tag 0 -> cleaned check_dirty', 'eq tag 1 -> cleaned check_dirty'
        require(original.count(before_body) == 1, 'mutation point changed')
        changed = original.replace(before_body, after_body, 1)
        report['provider_mutation'] = dict(before=before_body, after=after_body)
        for label, path, snapshot in (
            ('original', provider, checked),
            ('staged', staged, provider_snapshot.capture(staged, **opts)),
        ):
            path.write_text(changed)
            current = provider_snapshot.capture(path, **opts)
            require(current.interface == snapshot.interface, label+' changed API')
            require(current.revision != snapshot.revision, label+' unchanged revision')
            try:
                snapshot.require_current(**opts)
            except EditError as error:
                require(error.code == 'E_STALE', 'unrelated stale-authority refusal')
                report['observations'].append(dict(case=label, api_equal=True,
                    revision_changed=True, before=snapshot.revision,
                    after=current.revision, refusal=error.code))
            else:
                raise ValueError(label+' accepted stale body authority')
            path.write_text(original)
            snapshot.require_current(**opts)
            save()

        text = source.read_text()
        old, new = 'score(10,first,second,0)', 'score(11,first,second,0)'
        require(text.count(old) == 1, 'Source policy mutation point changed')
        original_graph, original_root = edit.source_graph(source, source.read_bytes())
        original_revision = edit.source_revision(original_graph, original_root)
        source.write_text(text.replace(old, new, 1))
        refreshed = load(source, Provider.for_source(provider, checked.interface))
        require(refreshed.api('run') == api, 'Source edit changed API')
        changed_graph, changed_root = edit.source_graph(source, source.read_bytes())
        changed_revision = edit.source_revision(changed_graph, changed_root)
        require(changed_revision != original_revision, 'Source edit unchanged graph')
        report['observations'].append(dict(case='Source-policy-body', api_equal=True,
            revision_changed=True, before=original_revision, after=changed_revision))
        report['source_mutation'] = dict(before=old, after=new)
        source.write_text(text)
        guard()
        report.update(status='passed', api=api)
        code = 0
    except Exception as error:
        report.update(status='failed', failure=str(error))
    save()
    (out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({k: report.get(k) for k in ('status', 'failure', 'observations')}))
    return code


if __name__ == '__main__':
    raise SystemExit(main())
