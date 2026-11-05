"""Check host-kind metadata receipts against authored visibility/type facts."""
from copy import deepcopy
from functools import lru_cache
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[3]
CONTRACT = Path(__file__).with_name('host-kinds.json')
PINS = {
    'baseline':'5dc082b6d085c75b2becca81c8b02005a7f87963',
    'candidate':'9ef5f6d47e20142bdc4f0120a35f9e8a59aa2239',
}


def require(value, message):
    if not value:
        raise ValueError(message)


def same(left, right, message):
    require(json.dumps(left, sort_keys=True)==json.dumps(right, sort_keys=True), message)


@lru_cache(maxsize=2)
def frozen_source(path):
    return subprocess.check_output(['git', 'show', PINS['baseline']+':'+path], cwd=ROOT, text=True)


def validate(baseline, candidate):
    facts = json.loads(CONTRACT.read_text())
    for data, phase in ((baseline, 'baseline'), (candidate, 'candidate')):
        require(data['phase']==phase and data['status']=='passed-'+phase+(
            '-host-kind-omission' if phase=='baseline' else '-host-kind-classification'), 'incomplete host-kind receipt')
        require(data['source_admission'] is False and data['runtime_execution'] is False, 'host-kind scope expanded')
        for key in ('source_revision', 'core_tools_built_from', 'query_dependency_refresh_revision'):
            require(type(data.get(key)) is str and re.fullmatch('[0-9a-f]{40}', data[key]), 'missing immutable query revision')
            same(data[key], PINS[phase], 'query receipt does not name its reviewed revision')
        same(data['query_dependency_refresh_revision'], data['source_revision'], 'query refresh has wrong revision')
        commands = {row['label']:row for row in data['commands']}
        queries = {row['label']:row['actual'] for row in data['queries']}
        require(len(commands)==len(data['commands'])==15 and len(queries)==len(data['queries'])==14, 'query coverage differs')
        require(set(commands)=={'refresh-query-dependencies', *queries}, 'missing raw query commands')
        for row in commands.values():
            require(type(row.get('argv')) is list and bool(row['argv']) and
                    all(type(value) is str for value in row['argv']) and bool(row['argv'][0]), 'malformed query arguments')
        build = commands['refresh-query-dependencies']; lake = build['argv'][0]
        same(build['argv'], [lake, 'build', 'declarations', 'Vive.Core.Declarations'], 'incomplete query refresh')
        require(type(build['returncode']) is int and build['returncode']==0 and
                type(build['stdout']) is str and build['stderr']=='', 'failed query refresh')
        expected_labels = set()
        for fixture, path in facts['fixtures'].items():
            source = '$VIVE_ROOT/'+path
            for mode, flags in (('public', []), ('within', ['--within']), ('snapshot', ['--snapshot'])):
                values = []
                for engine in ('compiled', 'interpreted'):
                    label = fixture+'-'+mode+'-'+engine; expected_labels.add(label)
                    require(label in queries, 'missing checked query')
                    query, command = queries[label], commands[label]
                    prefix = ['$VIVE_ROOT/core/.lake/build/bin/declarations'] if engine=='compiled' else [
                        lake, 'env', 'lean', '--run', 'tools/declarations.lean', '--']
                    same(command['argv'], [*prefix, *flags, source], 'wrong checked query path')
                    require(type(command['returncode']) is int and command['returncode']==0 and
                            command['stderr']=='', 'failed checked query')
                    same(json.loads(command['stdout']), query, 'raw query differs from retained metadata')
                    interface = query['interface'] if mode=='snapshot' else query
                    same([row['name'] for row in interface['nominals']], facts['nominal_order'], 'changed nominal order')
                    for row in interface['nominals']:
                        name = row['name']; local = fixture=='definitions' and mode=='within' and name in facts['defining_module_fields']
                        same(row['fields'], facts['defining_module_fields'][name] if local else facts['public_fields'][name], 'changed field visibility')
                        same(row['constructible'], True if local else facts['public_constructible'][name], 'changed packing visibility')
                        same(row['resource'], name in facts['resource_names'], 'changed resource identity')
                        same(row['hostOwned'], name in facts['host_owned_names'], 'changed opaque identity')
                        if phase=='candidate' and name in facts['host_views']:
                            require(row.get('hostView') is True, 'missing exact host marker')
                        else:
                            require('hostView' not in row, 'ordinary or old query gained host marker')
                    if mode=='snapshot':
                        require(type(query['version']) is int and query['version']==1 and query['entry']==source, 'wrong snapshot version/root')
                        paths = [path]+([] if fixture=='definitions' else [facts['fixtures']['definitions']])
                        same(query['sources'], [['$VIVE_ROOT/'+p, frozen_source(p)] for p in paths], 'changed frozen query inputs')
                    values.append(query)
                same(*values, 'compiled and interpreted queries disagree')
        for engine in ('compiled', 'interpreted'):
            label = 'private-host-'+engine; expected_labels.add(label)
            require(label in queries, 'missing private-host refusal')
            row = commands[label]
            prefix = ['$VIVE_ROOT/core/.lake/build/bin/declarations'] if engine=='compiled' else [
                lake, 'env', 'lean', '--run', 'tools/declarations.lean', '--']
            same(row['argv'], [*prefix, '$VIVE_ROOT/'+facts['private_host_refusal']], 'wrong refused source')
            require(type(row['returncode']) is int and row['returncode']==65 and row['stdout']=='' and
                    'expected an import' in row['stderr'], 'private-host admission changed')
            same(queries[label], dict(returncode=65, diagnostic=row['stderr']), 'raw refusal differs')
        same(sorted(queries), sorted(expected_labels), 'unexpected checked query')
    old = {row['label']:row['actual'] for row in baseline['queries']}
    for item in candidate['queries']:
        value = deepcopy(item['actual']); label = item['label']
        if not label.startswith('private-host-'):
            for row in (value['interface'] if '-snapshot-' in label else value)['nominals']:
                row.pop('hostView', None)
        same(value, old[label], 'metadata changed beyond positive host classification')
    return dict(checked_queries_per_phase=12, refusals_per_phase=2, runtime=False, source=False)
