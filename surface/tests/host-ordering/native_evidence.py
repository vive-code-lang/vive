"""Validate the complete bounded Rust-host receipt against frozen input tapes."""
from importlib import import_module
from functools import lru_cache
import json
from pathlib import Path
import re
import subprocess

from . import evidence

runner = import_module('surface.tests.host-ordering.run_native')
HERE = Path(__file__).resolve().parent
require, same = evidence.require, evidence.same
SOURCE_PIN = '5fb5151771f206422039bfb186e60f02af05a7e6'
FREEZES = {
    'native-plan.json':'ae16630a2d5ed2ad99e4fc302c3c816ddc06f2d3',
    'behavior.json':'4dcb3af2d02ac2090bcb9884f1c1d957494a746a',
    'provider-cases.json':'794c15428f7e7c2d3866b800d85d0a9ac02ebc68',
    'provider.vive':SOURCE_PIN, 'capture.vive':SOURCE_PIN,
}


from surface.tests.cross_layer.native_commands import interface_command

@lru_cache(maxsize=3)
def frozen_source(path):
    revision = ('783c0d500be2ef0e769f42051193913746fb0e98'
                if path.startswith('core/') else SOURCE_PIN)
    return subprocess.check_output(['git', 'show', revision+':'+path], cwd=HERE.parents[2], text=True)


def unique(rows, field, label):
    result = {}
    for row in rows:
        key = field(row)
        require(key not in result, 'duplicate '+label)
        result[key] = row
    return result


def validate(data):
    require(data['status'] == ('passed-Core-native-bindings-host-controls-only' if data.get('native_backend') == 'c' else 'passed-Core-nativeRust-host-controls-only'), 'incomplete native host gate')
    require(data['source_execution'] is False and data['reference_execution'] is False and
            data['native_execution'] is True, 'native host evidence scope changed')
    for key in ('source_revision', 'core_tools_built_from'):
        require(type(data.get(key)) is str and re.fullmatch('[0-9a-f]{40}', data[key]) is not None,
                'missing immutable native revision: '+key)
    same(data['core_validation'], evidence.validate(data['core_controls']), 'wrong Core prerequisite summary')
    same(sorted(data['freezes'], key=lambda row:row['path']),
         sorted([dict(path='surface/tests/host-ordering/'+name, revision=revision)
                 for name, revision in FREEZES.items()], key=lambda row:row['path']), 'changed native source pins')
    prior = unique(data['core_controls']['commands'], lambda c:c['label'], 'Core prerequisite command')
    lake = prior['lean-version']['argv'][0]
    same(prior['lean-version']['argv'], [lake, 'env', 'lean', '--version'], 'wrong prerequisite Lean command')
    for name, source in (('ordering', 'core/bench/defradb-ordering/host.vive'),
                         ('provider', 'surface/tests/host-ordering/provider.vive'),
                         ('capture', 'surface/tests/host-ordering/capture.vive')):
        source = '$VIVE_ROOT/'+source
        same(prior[name+'-admit']['argv'], ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', source],
             'wrong prerequisite admission path')
        same(prior[name+'-declarations']['argv'], ['$VIVE_ROOT/core/.lake/build/bin/declarations', source],
             'wrong prerequisite declaration path')
        same(prior[name+'-reference']['argv'], [lake, 'env', 'lean', '--run',
             '$VIVE_ROOT/surface/tests/host-ordering/HostReference.lean', source, '$CORE_RUN_ROOT/'+name+'-inputs.json'],
             'wrong prerequisite host input path')
    plan, behavior, controls = [json.loads((HERE/name).read_text())
                               for name in ('native-plan.json', 'behavior.json', 'provider-cases.json')]
    for key, value in (('plan', plan), ('behavior', behavior), ('provider_controls', controls)):
        same(data[key], value, 'changed frozen native '+key)
    units = runner.build_units(plan, behavior, controls)
    commands = unique(data['commands'], lambda c:c['label'], 'native command')
    artifacts = unique(data['artifacts'], lambda a:a['unit'], 'native artifact')
    observations = unique(data['observations'], lambda o:(o['unit'], o['mode'], o['case']), 'native observation')
    snapshots = unique(data['snapshots'], lambda s:s['group'], 'native snapshot')
    same(sorted(snapshots), sorted(group['id'] for group in plan['units']), 'native snapshot closure differs')
    wanted_commands, wanted_observations = set(), set()

    def command(label, argv=None):
        argv = interface_command(argv, native=data.get('native_backend') == 'c')
        wanted_commands.add(label)
        require(label in commands, 'missing native command: '+label)
        row = commands[label]
        require(type(row.get('returncode')) is int and row['returncode'] == 0 and 'outcome' not in row,
                'failed or interrupted native command: '+label)
        require(type(row.get('stdout')) is str and row.get('stderr') == '', 'lost native command streams')
        require(type(row.get('argv')) is list and all(type(a) is str for a in row['argv']), 'invalid native argv')
        if argv is not None:
            same(row['argv'], argv, 'wrong native command arguments: '+label)
        return row

    rust = data['rustc']
    require(type(rust['path']) is str and bool(rust['path']) and
            type(rust['target']) is str and re.fullmatch('[A-Za-z0-9_.-]+', rust['target']) is not None,
            'missing native Rust tool/target')
    same(command('rustc-version', [rust['path'], '-vV'])['stdout'], rust['verbose'], 'wrong rustc identity')
    require('host: '+rust['target'] in rust['verbose'].splitlines(), 'Rust host target disagrees')
    same(command('rustc-target-cfg', [rust['path'], '--print', 'cfg', '--target', rust['target']])['stdout'].splitlines(),
         rust['cfg'], 'wrong native target configuration')
    require('target_pointer_width="64"' in rust['cfg'], 'unqualified native word width')
    lean = command('lean-version')
    require(len(lean['argv']) == 4 and lean['argv'][1:] == ['env', 'lean', '--version'] and
            lean['stdout'].startswith('Lean (version '), 'missing Lean tool identity')
    for group in plan['units']:
        source = '$VIVE_ROOT/'+group['source']
        require(command(group['id']+'-admit', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', source])['stdout']
                .startswith('checked '), 'missing actual native provider admission')
        raw = command(group['id']+'-snapshot', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', source])
        snapshot = snapshots[group['id']]['snapshot']
        same(runner.decode(raw['stdout']), snapshot, 'raw snapshot/summary differs')
        require(type(snapshot['version']) is int and snapshot['version'] == 1 and snapshot['entry'] == source,
                'wrong native source snapshot')
        expected_sources = {'$VIVE_ROOT/core/bench/defradb-ordering/host.vive'}
        if group['id'] != 'ordering':
            expected_sources.add('$VIVE_ROOT/surface/tests/host-ordering/provider.vive')
        if group['id'] == 'capture-controls':
            expected_sources.add('$VIVE_ROOT/surface/tests/host-ordering/capture.vive')
        require(type(snapshot['sources']) is list and all(type(row) is list and len(row) == 2 and
                all(type(value) is str for value in row) for row in snapshot['sources']), 'malformed source pairs')
        sources = unique(snapshot['sources'], lambda row:row[0], 'snapshot source')
        same(sorted(sources), sorted(expected_sources), 'wrong retained source closure')
        for path, row in sources.items():
            same(row[1], frozen_source(path.removeprefix('$VIVE_ROOT/')), 'changed frozen Core source text')
    same(sorted(artifacts), sorted(unit['id'] for unit in units), 'native export coverage differs')
    for unit in units:
        try:
            runner.check_declaration(snapshots[unit['group']]['snapshot']['interface'], unit)
        except RuntimeError as error:
            raise ValueError(str(error)) from error
        artifact = artifacts[unit['id']]
        expected = {key:unit[key] for key in ('entry', 'source', 'input_records', 'host_schema')}
        expected.update(unit=unit['id'], carrier=unit['result_carrier'],
                        inputs=[{k:r[k] for k in ('order', 'index') if k in r} for r in unit['rows']])
        same({key:artifact[key] for key in expected}, expected, 'changed native artifact contract')
        same(artifact['observer'], runner.render_observer(unit, unit['rows']), 'changed authored Rust observer')
        exported = command(unit['id']+'-export', ['$VIVE_ROOT/core/tools/rust_host.py', 'export',
                           '$VIVE_ROOT/'+unit['source'], unit['entry']])
        require(bool(artifact['generated'].strip()), 'empty generated Rust')
        same(exported['stdout'], artifact['generated'], 'generated Rust differs from actual export')
        for profile in plan['profiles']:
            prefix = unit['id']+'-'+profile['name']
            binary = '$RUN_ROOT/'+unit['id']+'/'+profile['name']+'.bin'
            command(prefix+'-build', [rust['path'], '--edition=2021', '--target', rust['target'],
                    *profile['rustc_flags'], '-Dwarnings', '$RUN_ROOT/'+unit['id']+'/observer.rs', '-o', binary])
            for index, row in enumerate(unit['rows']):
                key = (unit['id'], profile['name'], row['id']); wanted_observations.add(key)
                require(key in observations, 'missing native observation')
                observation = observations[key]
                same(observation['inputs'], {k:row[k] for k in ('order', 'index') if k in row}, 'changed native input')
                expected = runner.expected_native(unit, row)
                same(observation['expected'], expected, 'changed literal native answer')
                same(observation['actual'], expected, 'wrong actual native answer')
                raw = command(prefix+'-'+row['id'], [binary, str(index)])
                same(runner.decode(raw['stdout']), expected, 'raw native output/summary differs')
    same(sorted(commands), sorted(wanted_commands), 'missing or extra native commands')
    same(sorted(observations), sorted(wanted_observations), 'missing or extra native observations')
    same([data[k] for k in ('core_admissions', 'declaration_snapshots', 'exports', 'builds', 'native_observations')],
         [3, 3, 13, 26, 120], 'native host counters differ')
    return dict(exports=13, builds=26, observations=120, source=False, native=True)
