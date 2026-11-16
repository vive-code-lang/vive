"""Bounded existing-package direct-return Reference/native receiver.

Inputs and expectations freeze before execution. The native entry counter is a
test-only observable host effect; Reference uses a pure stub and cannot count it.
"""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
STUDY = ROOT/'surface/authoring/public-owning-contracts'
PRIOR = ROOT/'surface/tests/resources/buffered-writer/uncertainty'

REFERENCE_MARKER = '''
proc helper_enter in data?:word ok data err -
  set data 0
  return ok
end
'''
NATIVE_MARKER = '''
private foreign trusted nounwind proc raw_helper_enter c bw_helper_enter in data?:word ok data err -
proc helper_enter in data?:word ok data err -
  call raw_helper_enter data else refused
  return ok
refused:
  return err
end
'''
MARKER_C = '''/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "combined.h"
static uint64_t helper_entries;
bool bw_helper_enter(uint64_t *data) {
    ++helper_entries;
    *data = 0;
    return true;
}
uint64_t bw_helper_entry_calls(void) { return helper_entries; }
'''


def require(value, message):
    if not value:
        raise ValueError(message)


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    loaded = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(loaded)
    return loaded


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def instrument(sources, kind):
    original = sources.client_source(kind)
    helper = sources.GUARDED if kind in ('scalar-extra', 'caller-argument-trap') else sources.DIRECT
    # A retained host effect precedes even the helper's first scalar guard.
    marked = sources.contracts.replace_once(helper, '{\n', '{\n  entered := mark_entry();\n')
    return sources.contracts.replace_once(original, helper, marked)+\
        '\nmark_entry()->Result[w.DoneValue,w.DoneValue] = helper_enter;\n'


def compare_cleanup(observed, expected):
    require((observed['ok'], observed['words'], observed['raw_words']) ==
            (False, [], [987654321]), 'cleanup output/sentinel differs')
    actor = observed['actor']
    require((actor['sink'], actor['final_live'], actor['phase'], actor['queue'],
             actor['terminal_count'], actor['counts']['close_attempts'], actor['counts']['closes'],
             actor['writer_identity'], actor['file_observed']) ==
            ([], False, 'Dead', [], 1, 1, 1, 'W17', True), 'cleanup physical settlement differs')
    for key in ('flush_outcome_calls', 'dirty_discard_calls', 'unknown_release_calls'):
        require(actor['counts'][key] == expected[key], 'cleanup count differs: '+key)
    for key in ('retry_calls', 'resolve_calls', 'clean_close_calls'):
        require(actor['counts'][key] == 0, 'unexpected cleanup operation: '+key)
    unknown = expected['unknown_release_calls'] == 1
    require(actor['released_tracking_bytes'] == ([17,33] if unknown else []),
            'cleanup tracking bytes differ')
    require(actor['discarded'] == ([] if unknown else [17,33]), 'cleanup discarded bytes differ')
    require(actor['actual_write_requests'] == [] and actor['actual_write_results'] == [],
            'cleanup unexpectedly wrote bytes')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--revision', required=True)
    parser.add_argument('--package-core', type=Path,
        default=Path(os.environ.get('VIVE_PACKAGE_CORE', ROOT/'core/.lake/build/bin/packageCore')))
    parser.add_argument('--cc', default='cc')
    args = parser.parse_args()
    require(args.output.is_absolute(), '--output must be an absolute fresh /tmp directory')
    out = args.output.resolve()
    require(out.is_relative_to(Path('/tmp')), 'fixtures and owned build cache belong under /tmp')
    out.mkdir(parents=True, exist_ok=False)
    report = dict(status='preparing', commands=[], reference=[], native=[], builds=[], retired=[])
    owned, cache, code = [], None, 1

    def save():
        (out/'report.json').write_text(json.dumps(report, indent=2)+'\n')

    def git(*argv):
        return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()

    try:
        require(sys.platform.startswith('linux'), 'Linux file actor required')
        revision = git('rev-parse', 'HEAD')
        require(revision == git('rev-parse', args.revision), 'HEAD differs')
        require(args.package_core.is_absolute() and args.package_core.is_file() and
                os.access(args.package_core, os.X_OK), 'absolute prebuilt packageCore required')
        cc = shutil.which(args.cc)
        require(cc, 'system C compiler required')
        tools = [args.package_core, Path(cc), ROOT/'vive', Path(__file__).resolve(),
                 HERE/'sources.py', STUDY/'package-probe.py']
        stats = {str(path):(path.stat().st_size, path.stat().st_mtime_ns) for path in tools}
        env = dict(os.environ, VIVE_PACKAGE_CORE=str(args.package_core))
        sources = module('returned_package_sources', HERE/'sources.py')
        model = module('returned_package_stimuli', PRIOR/'model.py')
        observer = module('returned_package_native_observer', PRIOR/'check.py')
        authority = module('returned_package_factory', HERE.parent/'public-owning-contracts/authority.py')
        for path in (sources.RECIPE, sources.contracts.BASE, PRIOR/'model.py', PRIOR/'check.py',
                     PRIOR/'provider.vive', PRIOR/'writer_actor.c', PRIOR/'writer_actor.h',
                     PRIOR/'host.c', HERE.parent/'public-owning-contracts/authority.py'):
            stats[str(path)] = (path.stat().st_size, path.stat().st_mtime_ns)
        cases = json.loads((PRIOR/'CASES.json').read_text())['rows']
        wires = json.loads((PRIOR/'WIRE.json').read_text())['rows']
        controls = json.loads((PRIOR/'CLEANUP-CONTROLS.json').read_text())['rows']
        require((len(cases), len(wires), len(controls)) == (6,6,3), 'frozen cohort changed')
        require([row['id'] for row in cases] == [row['id'] for row in wires], 'wire IDs differ')
        for name, pin, _count in sources.COHORTS:
            path = PRIOR/name
            require(path.read_bytes() == subprocess.check_output(['git','show',
                pin+':'+str(path.relative_to(ROOT))], cwd=ROOT), 'frozen cohort changed: '+name)

        def guard():
            require(git('rev-parse', 'HEAD') == revision, 'HEAD changed')
            for path, identity in stats.items():
                info = Path(path).stat()
                require((info.st_size, info.st_mtime_ns) == identity, 'tool/input changed: '+path)

        def run(label, argv):
            guard()
            command = list(map(str, argv))
            try:
                result = subprocess.run(command, cwd=ROOT, env=env, capture_output=True,
                                        text=True, timeout=600)
                record = dict(label=label, argv=command, expected=0, exit=result.returncode,
                              stdout=result.stdout, stderr=result.stderr)
            except subprocess.TimeoutExpired as error:
                def decoded(value):
                    return value.decode(errors='replace') if isinstance(value, bytes) else value or ''
                record = dict(label=label, argv=command, expected=0, exit=None, status='timeout',
                              stdout=decoded(error.stdout), stderr=decoded(error.stderr))
                report['commands'].append(record)
                report['child_timeout'] = True
                save()
                raise
            report['commands'].append(record)
            save()
            require(result.returncode == 0, label+': unexpected exit '+str(result.returncode))
            guard()
            return result.stdout

        scaffold = out/'scaffold'
        run('prepare-existing-package-recipe', [sys.executable, STUDY/'package-probe.py',
            '--output', scaffold, '--revision', revision, '--package-core', args.package_core])
        require(json.loads((scaffold/'report.json').read_text())['status'] == 'prepared',
                'scaffold was not prepared')
        external, raw, cache = scaffold/'external-client', scaffold/'raw', scaffold/'cache'
        client, provider = external/'client.vive', raw/'provider.vive'
        inputs, support = out/'inputs', out/'support'
        inputs.mkdir()
        support.mkdir()
        combined = support/'combined.h'
        combined.write_text('/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */\n'+
            '#include '+json.dumps(str(PRIOR/'writer_actor.h'))+'\n'+
            'bool bw_helper_enter(uint64_t *data);\nuint64_t bw_helper_entry_calls(void);\n')
        marker = support/'marker.c'
        marker.write_text(MARKER_C)
        host = support/'host.c'
        host.write_text(sources.contracts.replace_once((PRIOR/'host.c').read_text(),
            'bw_actor_report(); puts("}");',
            'bw_actor_report(); printf(",\\"helper_entry_calls\\":%" PRIu64 "}\\n",bw_helper_entry_calls());'))
        clients = {}
        for kind in sources.ACCEPTED:
            path = inputs/(kind+'-client.vive')
            path.write_text(instrument(sources, kind))
            clients[kind] = str(path)
        native_provider = inputs/'native-provider.vive'
        native_provider.write_text((PRIOR/'provider.vive').read_text()+authority.FACTORY+NATIVE_MARKER)
        steps = []
        for kind in sources.ACCEPTED:
            # Only the two direct visibility variants repeat the full retained
            # cohort. Each scalar timing variant gets a normal and a trap row.
            indexes = range(6) if kind in ('private-direct', 'public-direct') else (0,)
            for index in indexes:
                row = cases[index]
                steps.append(dict(id=kind+'-'+row['id'], kind=kind, cohort='reused-original',
                    scenario=index, actions=row['actions'], inputs=list(map(int,row['inputs'])),
                    expected_reference=dict(status='ok',result=wires[index]['words'][0]),
                    original_case=index, helper_entry_calls=1))
            if kind in ('private-direct', 'public-direct'):
                for index in (1,2):
                    control = controls[index]
                    steps.append(dict(id=kind+'-'+control['id'], kind=kind, cohort='reused-cleanup',
                        scenario=index+6, actions=cases[2 if index == 2 else 0]['actions'],
                        inputs=list(map(int,control['inputs'])), expected_reference=dict(status='err',result=None),
                        core_refusal=index == 1, invalid_payload=index == 2,
                        cleanup=control['expected'], helper_entry_calls=1))
            else:
                expected_entry = 1 if kind == 'scalar-extra' else 0
                steps.append(dict(id=kind+'-guard1', kind=kind, cohort='entry-timing', scenario=6,
                    actions=cases[0]['actions'], inputs=[17,33,0,1],
                    expected_reference=dict(status='err',result=None), cleanup=controls[0]['expected'],
                    helper_entry_calls=expected_entry))
        for step in steps:
            path = inputs/(step['id']+'-reference-provider.vive')
            path.write_text(model.source(step['actions'], core_refusal=step.get('core_refusal',False),
                invalid_payload=step.get('invalid_payload',False))+authority.FACTORY+REFERENCE_MARKER)
            step['reference_provider'] = str(path)
            step['reference_argv'] = list(map(str,[ROOT/'vive','package','run',external,
                '--cache',cache,'--entry','client.run','--inputs',*step['inputs']]))
        require(len(steps) == 20, 'bounded matrix changed')
        manifest = external/'vive.toml'
        original_manifest = manifest.read_text()
        native_manifest = original_manifest+'\n[exports]\n"client.run"="vive_writer_run"\n'+\
            '\n[native]\ntrust=["writer_raw@1/provider.vive"]\n'
        (inputs/'native-manifest.toml').write_text(native_manifest)
        profiles = []
        for profile, opt in (('dev','0'), ('release','3')):
            work = out/profile
            work.mkdir()
            actor_object, marker_object = work/'actor.o', work/'marker.o'
            owned.extend([('object',actor_object), ('object',marker_object)])
            common = [cc,'-std=c11','-D_POSIX_C_SOURCE=200809L','-fPIC','-O'+opt,'-I',PRIOR]
            entry = dict(profile=profile, opt=opt,
                actor_cc=list(map(str,[*common,'-c',PRIOR/'writer_actor.c','-o',actor_object])),
                marker_cc=list(map(str,[*common,'-c',marker,'-o',marker_object])), variants=[])
            for kind in sources.ACCEPTED:
                archive, binary = work/('lib'+kind+'.a'), work/(kind+'-native')
                owned.extend([('archive',archive), ('executable',binary)])
                build = [ROOT/'vive','package','build',external,'--cache',cache,'--profile',profile,
                    '--kind','static','--cc',cc,'--cflag=-include','--cflag='+str(combined),
                    '--provider-object',actor_object,'--provider-object',marker_object,'--output',archive]
                link = [cc,'-std=c11','-D_POSIX_C_SOURCE=200809L','-O'+opt,'-I',PRIOR,
                        '-include',combined,host,archive,'-o',binary]
                entry['variants'].append(dict(kind=kind, package_build=list(map(str,build)),
                    host_cc=list(map(str,link)), runs=[dict(id=step['id'],argv=list(map(str,
                        [binary,step['scenario'],*step['inputs']]))) for step in steps if step['kind'] == kind]))
            profiles.append(entry)
        plan = dict(revision=revision, steps=steps, profiles=profiles, clients=clients,
            expected_counts=dict(reference=20,native=40,builds=8),
            original_cases=cases, wire=wires, cleanup_controls=controls,
            eligibility='Existing checked stored Core WriteState nominal only; no split-exit Queued/Retry or constructor representation synthesis.',
            topology='Actor and entry-marker objects compile once per profile; each enters each static archive once via provider-object; host links the archive only.',
            scope='Finite package direct-return qualification: informed six-history/two-cleanup reuse for private/public, plus two scalar-entry timing contexts and normal controls.',
            caveats=[
                'Instrumented clients differ only by a private scalar mark_entry provider and its first relay-body call; no owning conversion or new language contract.',
                'Reference marker is a pure constant stub: its score observations do not establish helper entry timing or native file effects.',
                'Native marker increments an externally observed counter; guard1 must count0 before caller transfer and count1 after helper entry. Cleanup counts alone cannot distinguish these histories.',
                'Native Code64 must release selected Uncertain once and never discard old Dirty; consumed refusal has only its provider discard. Every failure preserves sentinel987654321.',
                'Original histories and cleanup controls keep their pinned provenance, not new independent cohorts. CloseErr7 stays in its separate existing packet and is not rerun here.',
                'Existing raw-module trust is explicit for the test providers. No native owning entry, compiler rebuild, native theorem, production profile or whole-agent gain is claimed.',
            ], input_hashes={str(path.relative_to(out)):sha256(path)
                for path in [*inputs.iterdir(),*support.iterdir()] if path.is_file()})
        (out/'plan.json').write_text(json.dumps(plan, indent=2)+'\n')
        # Guard retained source/C inputs as well as the prebuilt tools. Scratch
        # client/provider paths intentionally change; their frozen inputs do not.
        for path in [*inputs.iterdir(),*support.iterdir()]:
            if path.is_file():
                stats[str(path)] = (path.stat().st_size, path.stat().st_mtime_ns)
        report.update(status='running',revision=revision,scope=plan['scope'],topology=plan['topology'],
                      caveats=plan['caveats'], tools=stats)
        save()
        for step in steps:
            client.write_bytes(Path(clients[step['kind']]).read_bytes())
            provider.write_bytes(Path(step['reference_provider']).read_bytes())
            observed = json.loads(run('reference-'+step['id'], step['reference_argv']))
            report['reference'].append(dict(id=step['id'],cohort=step['cohort'],observed=observed,
                                            expected=step['expected_reference']))
            save()
            require(observed == step['expected_reference'], step['id']+': Reference result differs')
        provider.write_bytes(native_provider.read_bytes())
        manifest.write_text(native_manifest)
        by_id = {step['id']:step for step in steps}
        for profile in profiles:
            name = profile['profile']
            run(name+'-actor-cc',profile['actor_cc'])
            run(name+'-marker-cc',profile['marker_cc'])
            for variant in profile['variants']:
                kind = variant['kind']
                client.write_bytes(Path(clients[kind]).read_bytes())
                built = json.loads(run(name+'-'+kind+'-package-build',variant['package_build']))
                report['builds'].append(dict(profile=name,kind=kind,observed=built))
                run(name+'-'+kind+'-host-cc',variant['host_cc'])
                for invocation in variant['runs']:
                    step = by_id[invocation['id']]
                    observed = json.loads(run(name+'-'+step['id'],invocation['argv']))
                    report['native'].append(dict(profile=name,opt=profile['opt'],id=step['id'],
                        cohort=step['cohort'],observed=observed,expected_entry_calls=step['helper_entry_calls']))
                    save()
                    require(observed['helper_entry_calls'] == step['helper_entry_calls'],
                            step['id']+': observable helper entry count differs')
                    if 'original_case' in step:
                        index = step['original_case']
                        observer.compare_native(observed,cases[index],wires[index])
                    else:
                        compare_cleanup(observed,step['cleanup'])
        require((len(report['reference']),len(report['native']),len(report['builds'])) == (20,40,8),
                'incomplete bounded matrix')
        guard()
        report.update(status='passed', counts=dict(reference=20,native=40,builds=8))
        code = 0
    except Exception as error:
        report.update(status='failed', failure=str(error))
    finally:
        if report.get('child_timeout'):
            report['retained_after_timeout'] = [str(path) for _,path in owned if path.exists()]
        else:
            for kind, path in owned:
                if path.is_file():
                    info = path.stat()
                    report['retired'].append(dict(kind=kind,path=str(path),bytes=info.st_size,
                        allocated=info.st_blocks*512,sha256=sha256(path)))
                    path.unlink()
        if code == 0 and cache and cache.is_dir():
            files = [path for path in cache.rglob('*') if path.is_file()]
            report['retired_cache'] = dict(path=str(cache),files=len(files),
                bytes=sum(path.stat().st_size for path in files),
                allocated=sum(path.stat().st_blocks*512 for path in files))
            shutil.rmtree(cache)
        elif cache and cache.exists():
            report['retained_failure_cache'] = str(cache)
        save()
        (out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({key:report.get(key) for key in ('status','failure','counts')}))
    return code


if __name__ == '__main__':
    raise SystemExit(main())
