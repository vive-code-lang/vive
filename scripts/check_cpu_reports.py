"""Review both CPU reports against one committed compatibility manifest."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
TARGETS = {'linux_x86_64': ('Linux-', 'x86_64'), 'macosx_15_0_arm64': ('macOS-', 'arm64')}


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def unique(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs), 'duplicate JSON key')
    return result


def review(report, target, revision, manifest):
    os_name, arch = TARGETS[target]
    host = report['platform']
    require(type(host) is str and host.startswith(os_name) and arch in host.split('-'), 'wrong host')
    require(report['git_base'] == revision, 'wrong candidate')
    require(report['edition'] == manifest['edition'] and type(report['contract_revision']) is int
            and report['contract_revision'] == manifest['contract_revision']
            and report['reviewed_core_revision'] == manifest['core_reviewed_commit'], 'wrong contract')
    tools = report['toolchains']
    for key in ('lean', 'cc', 'rust'):
        require(type(tools[key]) is str and tools[key].strip(), f'missing {key} version')
    clients = {case['id']: case for case in manifest['cpu_conformance']}
    require(clients and len(clients) == len(manifest['cpu_conformance']), 'invalid candidate manifest')
    rows = report['cases']
    require(type(rows) is list and len(rows) == len(clients), 'incomplete client inventory')
    failed = {}
    for row in rows:
        name = row['id']
        require(name in clients, 'unexpected or repeated client')
        case = clients.pop(name)
        path = case['path']
        argv = ['-m', 'unittest', path.removesuffix('.py').replace('/', '.')] if case.get('unittest') else [path]
        command = row['command']
        require(type(command) is list and command[1:] == argv and type(command[0]) is str
                and re.fullmatch(r'python(?:3(?:\.\d+)?)?', Path(command[0]).name), f'{name}: wrong command')
        require(type(row['stdout']) is str and type(row['stderr']) is str, f'{name}: missing logs')
        require(type(row['status']) is int, f'{name}: invalid status')
        if row['status']:
            failed[name] = row['status']
    require(report['passed'] is (not failed), 'summary contradicts client exits')
    return dict(host=host, clients=len(rows), failed=failed, toolchains=tools)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('revision', help='full Git commit of the wheel run')
    parser.add_argument('directory', type=Path, help='downloaded cpu-* artifact directories')
    args = parser.parse_args()
    if not re.fullmatch('[0-9a-f]{40}', args.revision):
        parser.error('expected a full lowercase revision')
    raw = subprocess.check_output(['git', 'show', args.revision + ':docs/spec/compatibility.json'], cwd=ROOT)
    manifest = json.loads(raw, object_pairs_hook=unique)
    results = {}
    for target in TARGETS:
        try:
            data = (args.directory / ('cpu-' + target) / 'cpu.json').read_bytes()
            results[target] = review(json.loads(data, object_pairs_hook=unique), target, args.revision, manifest)
            results[target]['sha256'] = sha256(data).hexdigest()
        except (OSError, ValueError, TypeError, KeyError) as error:
            results[target] = dict(error=str(error))
    print(json.dumps(dict(revision=args.revision, targets=results), indent=2))
    return int(any('error' in row or row['failed'] for row in results.values()))


if __name__ == '__main__':
    raise SystemExit(main())
