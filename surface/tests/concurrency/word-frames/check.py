"""Finite Core-only two-stage span bridge; pointer ABI, no Surface admission grant."""
import argparse
from collections import Counter
import errno
import ast
import hashlib
import re
import stat
from types import SimpleNamespace
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tomllib

HERE = Path(__file__).resolve().parent
PREFIX, SUFFIX = [987654301, 987654302], [987654303, 987654304]
PROTOTYPE = '''#pragma once
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_span_bridge(const uint64_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
'''


def require(ok, message):
    if not ok: raise ValueError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=Path.cwd())
    parser.add_argument('--packet', type=Path, required=True)
    parser.add_argument('--packet-revision', required=True)
    parser.add_argument('--revision', required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--cc', default='cc')
    args = parser.parse_args()
    root, packet_root = args.root.resolve(), args.packet.resolve()
    core, actor = root/'core', root/'core/bench/concurrency'
    out = args.output.resolve(); out.mkdir(parents=True, exist_ok=False)
    report = dict(status='running', commands=[], reference=[], native=[], controls=[], products=[], retired=[],
        scope='One finite Core bridge experiment; no Source Words permission or generated value SDK qualification.',
        reference_word_backing_poststate='UNOBSERVED: existing SpanReference reports outputs/held/byte regions, not word backing. No input-array echo is treated as observation.',
        cleanup_runtime_scope='All selected diagnostic outcomes exercise selected cleanup. Whole-root open failure and dispatch ordinary err are unactivated; no child-drop/free counts are observed.')
    owned, status = [], 1
    def git(*argv): return subprocess.check_output(['git', *map(str, argv)], cwd=root, text=True).strip()
    def save():
        path = out/'report.next.json'; path.write_text(json.dumps(report, indent=2)+'\n'); path.replace(out/'report.json')
    try:
        require(sys.platform.startswith('linux'), 'actual Linux pthread actor required')
        head = git('rev-parse', 'HEAD'); require(head == git('rev-parse', args.revision), 'HEAD differs from authorized revision')
        helper_path = root/'surface/tests/resources/stack-four/check.py'
        reference = root/'surface/tests/libraries/word-spans/SpanReference.lean'
        require(helper_path.read_bytes() == subprocess.check_output(['git','show','ea5b0d87a:'+str(helper_path.relative_to(root))], cwd=root), 'frozen helper differs before loading guard functions')
        # Reuse only frozen pure guard functions, without importing the Surface frontend.
        names = {'require','identity','stat_identity','guarded_identity','lean_imports','lean_project_closure',
                 'source_io_package','lean_native_dependencies'}
        definitions = [n for n in ast.parse(helper_path.read_text()).body if isinstance(n, ast.FunctionDef) and n.name in names]
        require({n.name for n in definitions} == names, 'frozen guard helper functions changed')
        namespace = dict(Path=Path, hashlib=hashlib, re=re, stat=stat, sys=sys, tomllib=tomllib, CORE=core, REFERENCE=reference)
        exec(compile(ast.Module(body=definitions, type_ignores=[]), str(helper_path), 'exec'), namespace)
        h = SimpleNamespace(**{name:namespace[name] for name in names})
        frozen = git('rev-parse', args.packet_revision)
        pins = [(frozen, packet_root/name) for name in ['bridge.vive', 'CASES.json']] + [('ea5b0d87a', helper_path), ('4f5029dc2', reference)]
        pins += [(head, HERE/name) for name in ['check.py', 'host.c']]
        for revision, path in pins:
            require(path.is_relative_to(root) and path.read_bytes() == subprocess.check_output(
                ['git', 'show', revision+':'+str(path.relative_to(root))], cwd=root), 'unfrozen input '+str(path))
        packet = json.loads((packet_root/'CASES.json').read_text())
        cases, denied = packet['ordinary_cases'], packet['native_only_EAGAIN']
        require(len(cases) == 7 and len(packet['negative_controls']) == 3, 'frozen cohort changed')
        for row in [*cases, denied]:
            require(len(row['indices']) == 2 and len(row['root']) <= 64 and len(row['words']) == 3 and
                all(type(n) is int and 0 <= n < 2**64 for n in [*row['root'], *row['indices'], *row['words']]), 'invalid packet word')
        lean_roots, modules, sdk = h.lean_project_closure(reader=reference, core=core)
        native_dependencies = h.lean_native_dependencies(modules, core=core)
        paths = [p for _, p in pins] + [root/'LICENSE', root/'NOTICE', core/'lean-toolchain']
        paths += [v['source'] for v in modules.values()] + list((core/'runtime').glob('*.h')) + native_dependencies
        paths += [actor/name for name in ['linux_launch_actor.c', 'linux_launch_actor.h', 'linux_thread_refusal.h']]
        require(not git('status', '--porcelain', '--untracked-files=no', '--', 'core', *paths), 'guarded sources must be committed and clean')
        inputs = {str(p): h.guarded_identity(p) for p in sorted(set(paths))}
        artifacts = {name: dict(path=str(v['artifact']), **h.guarded_identity(v['artifact'])) for name, v in modules.items()}
        cc = shutil.which(args.cc)
        require(cc and args.lake.is_absolute() and args.lake.is_file(), 'require cc and absolute pinned Lake; no autobuild')
        tools = dict(vive=core/'.lake/build/bin/vive', nativeC=core/'.lake/build/bin/nativeC',
                     cc=Path(cc), lake=args.lake, lean=args.lake.parent/'lean', python=Path(sys.executable).resolve())
        tool_ids = {name: dict(path=str(path), **h.guarded_identity(path)) for name, path in tools.items()}
        report.update(revision=head, packet_revision=frozen, core_tree=git('rev-parse', 'HEAD:core'), packet=packet,
            inputs=inputs, tools_before=tool_ids, lean_closure=dict(roots=lean_roots, modules={n: dict(source=str(v['source']), imports=v['imports']) for n,v in modules.items()}, artifacts_before=artifacts, sdk_boundaries=sdk),
            build_provenance='UNKNOWN prebuilt Core executable association; no receiver build/repair',
            freezes=[dict(revision=r, path=str(p.relative_to(root))) for r,p in pins],
            guard_boundary='Lean closure records source-declared imports and existing artifact hashes; guarded inputs include local native dependencies. Neither establishes source/artifact consistency; SDK boundary remains separate.')
        def guard():
            require(git('rev-parse', 'HEAD') == head, 'HEAD changed')
            require(all(h.stat_identity(Path(p)) == v['stat'] for p,v in inputs.items()), 'input changed')
            require(all(h.stat_identity(tools[n]) == v['stat'] for n,v in tool_ids.items()), 'tool changed')
            require(all(h.stat_identity(modules[n]['artifact']) == v['stat'] for n,v in artifacts.items()), 'Lean artifact changed')
            require(not git('status', '--porcelain', '--untracked-files=no', '--', 'core', *paths), 'guarded working sources changed')
        environment = dict(os.environ, PATH=str(args.lake.parent)+os.pathsep+os.environ.get('PATH', ''))
        def run(label, argv, expected=0, cwd=core):
            guard(); argv = list(map(str, argv))
            try: result = subprocess.run(argv, cwd=cwd, env=environment, capture_output=True, text=True, timeout=600)
            except subprocess.TimeoutExpired as error:
                report['commands'].append(dict(label=label, argv=argv, outcome='timeout', stdout=repr(error.stdout), stderr=repr(error.stderr))); save(); raise
            report['commands'].append(dict(label=label, argv=argv, cwd=str(cwd), exit=result.returncode, stdout=result.stdout, stderr=result.stderr)); save()
            require(result.returncode == expected, label+' unexpected exit: '+str(result.returncode)+' '+result.stderr)
            guard(); return result
        source = (packet_root/'bridge.vive').read_text(); fixture = out/'bridge.vive'; fixture.write_text(source)
        (out/'CASES.json').write_bytes((packet_root/'CASES.json').read_bytes())
        run('Core-admission', [tools['vive'], 'check', fixture])
        call = '  call span_pair_dispatch left_child right_child i j code a b -> selected trapped'
        require(source.count(call) == 1, 'exact outer call selector changed')
        local_parallel = '''  parallel span_pair_read left_child i a | span_pair_read right_child j b -> local_both local_left local_right local_neither local_unstarted
local_both:
  set code 3
  jump selected
local_left:
  set b 0
  set code 1
  jump selected
local_right:
  set a 0
  set code 2
  jump selected
local_neither:
  set a 0
  set b 0
  set code 0
  jump selected
local_unstarted:
  set a 0
  set b 0
  set code 255
  jump selected'''
        negatives = [('direct-local-span-parallel', source.replace(call, local_parallel), "'span' is not mobile"),
            ('duplicate-bare-root', source.replace(call, call.replace('left_child right_child', 'root root')), 'duplicate slot in call'),
            ('drop-parent-before-children', source.replace(call, '  drop root\n'+call), 'a borrowed parameter cannot be dropped')]
        for name, text, reason in negatives:
            path = out/(name+'.vive'); path.write_text(text)
            result = run('negative-'+name, [tools['vive'], 'check', path], expected=1)
            require(reason in result.stderr, 'wrong negative reason '+name)
            report['controls'].append(dict(id=name, exit=1, required_reason=reason, source=h.identity(path)))
        tape = [dict(id=c['id'], procedure=packet['entry'], backing=[*PREFIX,*c['root'],*SUFFIX], begin=2, end=2+len(c['root']), inputs=c['indices']) for c in cases]
        (out/'inputs.json').write_text(json.dumps(tape)+'\n')
        observations = json.loads(run('Reference', [args.lake, 'env', 'lean', '--run', reference, fixture, out/'inputs.json']).stdout)
        require(len(observations) == 7, 'Reference row count')
        for case, observed in zip(cases, observations):
            require(observed == dict(id=case['id'], ok=case['expected_Core_ok'], words=case['words'], fault=None,
                allocations=0, owners_created=0, owners_released=[], elements_held=0, byte_regions=[]), 'Reference '+case['id'])
        report['reference'] = observations
        generated = out/'pointer.c'; generated.write_text(run('pointer-export', [tools['nativeC'], 'export', fixture, packet['entry'], 'vive_span_bridge']).stdout)
        (out/'CALLER.h').write_text(PROTOTYPE)
        binary = out/'host-O2.bin'; owned.append(binary)
        run('pointer-cc-O2', [tools['cc'], '-std=c11', '-O2', '-Werror=incompatible-pointer-types', '-pthread', '-Wl,--export-dynamic',
            '-include', out/'CALLER.h', '-I', core/'runtime', '-I', actor, generated, HERE/'host.c', actor/'linux_launch_actor.c', '-ldl', '-o', binary])
        report['products'].append(dict(generated_pointer=h.identity(generated), authored_forced_prototype=h.identity(out/'CALLER.h'), binary=h.identity(binary)))
        trials = [(c['id'], c, 'admit') for c in cases] + [('native-actual-EAGAIN', denied, 'refuse')]
        for name, case, policy in trials:
            got = json.loads(run('native-'+name, [binary, policy, *case['indices'], len(case['root']), *case['root']]).stdout)
            phases = [1,1,1,1,1,0] if policy == 'admit' else [1,0,0,0,0,errno.EAGAIN]
            require(got == dict(ok=case['expected_Core_ok'], words=case['words'], raw_words=case['words'],
                backing=[*PREFIX,*case['root'],*SUFFIX], canaries=True, phases=phases), 'native '+name)
            report['native'].append(dict(id=name, policy=policy, observed=got)); save()
        guard()
        report.update(inputs_after={p:h.guarded_identity(Path(p)) for p in inputs}, tools_after={n:h.guarded_identity(p) for n,p in tools.items()},
            lean_artifacts_after={n:h.guarded_identity(v['artifact']) for n,v in modules.items()},
            counts=dict(original_manual_rows=7, Reference=7, pointer_native=8, separate_native_EAGAIN=1, static_refusals=3, value_SDK=0),
            command_exits=dict(Counter(str(c['exit']) for c in report['commands'])))
        report['status'] = 'passed'; status = 0
        print('Core span bridge: 7 Reference / 8 pointer observations / 3 static refusals; no Source grant')
    except BaseException as error:
        report.update(status='failed', error=repr(error))
        raise
    finally:
        for binary in owned:
            if binary.exists():
                report['retired'].append(dict(path=str(binary), **h.identity(binary))); binary.unlink()
        save(); (out/'actual.exit').write_text(str(status)+'\n')


if __name__ == '__main__': main()
