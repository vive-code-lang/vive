#!/usr/bin/env python3
"""Real-loader identity controls; source-only replies never grant admission."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from surface.tools.core_interface import CoreSourceRejected
from surface.tools import provider_snapshot as snapshot, resource_edit
from surface.tools.edit import EditError

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', required=True, type=Path)
    parser.add_argument('--artifacts', required=True, type=Path)
    parser.add_argument('--core-query', choices=('interpreted', 'compiled'), default='interpreted')
    args = parser.parse_args()
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    for file in (HERE/'fixtures').glob('*.vive'): shutil.copyfile(file, out/file.name)
    provider, source = out/'provider.vive', out/'client.vive'
    lake = args.lake.absolute()
    report = dict(format='source-only-provider-recheck-v1', status='running', core_query=args.core_query,
        source_revision=subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
        source_dirty=bool(subprocess.check_output(['git', 'status', '--porcelain', '--',
            'core', 'surface/tools', 'surface/vive', str(HERE)], cwd=ROOT, text=True).strip()), cases=[])

    def save():
        p = out/'report.tmp'; p.write_text(json.dumps(report, indent=2)+'\n'); p.replace(out/'report.json')
    def passed(name, **facts):
        report['cases'].append(dict(id=name, status='pass', **facts)); save()
    def stale(before):
        try: before.require_current(mode='sources', lake=lake, engine=args.core_query)
        except EditError as error: assert error.code == 'E_STALE'
        else: raise AssertionError('changed source closure accepted')

    save()
    try:
        before = snapshot.capture(provider, lake=lake, engine=args.core_query)
        only = snapshot.capture_sources(provider, lake=lake, engine=args.core_query)
        assert not hasattr(only, 'interface')
        assert vars(only) == {k:v for k,v in vars(before).items() if k != 'interface'}
        assert before.require_current(mode='sources', lake=lake, engine=args.core_query) == only
        passed('equal-checked-source-identity', files=len(only.sources), interface_authority=False)

        inspections = [resource_edit.inspect(source, 'choose', provider, lake=lake, recheck=m, core_query=args.core_query)
                       for m in ('checked', 'sources')]
        assert inspections[0] == inspections[1]
        original = source.read_bytes(); replies = []
        for mode in ('checked', 'sources'):
            replies.append(resource_edit.apply(source, 'choose', inspections[0]['revision'],
                '{ return Seed(3); }', provider, lake=lake, recheck=mode, core_query=args.core_query))
            assert source.read_bytes() == original.replace(b'{ return seed; }', b'{ return Seed(3); }')
            source.write_bytes(original)
        assert replies[0] == replies[1]
        passed('same-inspection-and-application-replies', one_body_only=True)

        for name in ('provider.vive', 'number.vive', 'unused.vive'):
            path = out/name; saved = path.read_bytes()
            path.write_bytes(saved+b'\n# changed source\n')
            stale(before); path.write_bytes(saved)
        passed('private-loaded-and-unused-source-change', stale_refusals=3)

        leaf = out/'number.vive'; saved = leaf.read_bytes()
        leaf.write_bytes(saved.replace(b'set value 7', b'drop missing'))
        invalid = snapshot.capture_sources(provider, lake=lake, engine=args.core_query)
        assert not hasattr(invalid, 'interface') and invalid.revision != before.revision
        stale(before)
        try: snapshot.capture(provider, lake=lake, engine=args.core_query)
        except CoreSourceRejected: pass
        else: raise AssertionError('invalid program gained checked authority')
        leaf.write_bytes(saved)
        passed('invalid-source-is-identity-only', checked_capture_rejected=True, stale_rejected=True)

        left, right = out/'left.vive', out/'right.vive'
        left.write_bytes(saved); right.write_bytes(saved)
        leaf.unlink(); leaf.symlink_to(left.name)
        linked = snapshot.capture(provider, lake=lake, engine=args.core_query)
        leaf.unlink(); leaf.symlink_to(right.name)
        linked.check_bytes(); stale(linked)
        leaf.unlink(); leaf.write_bytes(saved)
        passed('equal-byte-import-retarget', old_canonical_bytes_intact=True)

        query = snapshot.read_projection
        def changed_after_read(*a, **kw):
            result = query(*a, **kw)
            leaf.write_bytes(saved+b'\n# post-read change\n')
            return result
        with patch.object(snapshot, 'read_projection', changed_after_read):
            try: snapshot.capture_sources(provider, lake=lake, engine=args.core_query)
            except EditError as error: assert error.code == 'E_STALE'
            else: raise AssertionError('post-read mutation accepted')
        leaf.write_bytes(saved)
        passed('post-loader-source-mutation', stale_rejected=True)

        leaf.write_bytes(saved.replace(b'\n', b'\r\n'))
        checked, only = snapshot.capture(provider, lake=lake, engine=args.core_query), snapshot.capture_sources(provider, lake=lake, engine=args.core_query)
        assert checked.revision == only.revision != before.revision
        assert dict(only.sources)[str(leaf)] == leaf.read_bytes().decode()
        passed('crlf-exact-bytes', checked_and_loader_identity_equal=True)
        leaf.unlink()
        try: snapshot.capture_sources(provider, lake=lake, engine=args.core_query)
        except RuntimeError: pass
        else: raise AssertionError('missing source accepted')
        leaf.write_bytes(saved)
        passed('missing-source-refusal')

        # One linked Core module may contain multiple lexical Surface files.
        entry, helper = out/'entry.vive', out/'helper.vive'
        entry.write_text('module entry; import helper; pub run(n:helper.N)->helper.N {return helper.step(n);}')
        helper.write_text('module helper; pub domain N=0..10; pub step(n:N)->N {return n;}')
        linked = snapshot.capture(entry, lake=lake, engine=args.core_query)
        assert linked.sources == ((str(entry), entry.read_text()), (str(helper), helper.read_text()))
        linked.require_current(mode='sources', lake=lake, engine=args.core_query)
        helper.write_text(helper.read_text().replace('return n;', 'return 1;'))
        stale(linked)
        passed('lexical-provider-import-change', stale_rejected=True)

        report['status'] = 'passed'; save(); print(f"PASS: {len(report['cases'])} real-loader source-only controls")
    except BaseException:
        report['status'] = 'failed'; save(); raise


if __name__ == '__main__': main()
