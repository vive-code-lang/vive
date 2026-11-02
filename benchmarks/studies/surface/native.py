"""Bounded runs of the project's existing provider, export and borrowed-byte workloads."""
import json
import os
from pathlib import Path
import shutil
import sys
from time import perf_counter_ns

from surface.bench.provider_queries import FIXTURES, measured_process
from surface.compiler.frontend import Checked, Emitter
from surface.compiler.shared import emit_shared


class Stages:
    def __init__(self):
        self.rows = []

    def run(self, stage, argv):
        start = perf_counter_ns()
        code, stdout, stderr, usage = measured_process(argv)
        elapsed = perf_counter_ns() - start
        if code:
            raise RuntimeError(f"{stage} exited {code}: {' '.join(map(str, argv))}\n{stderr}{stdout}")
        self.rows.append(dict(stage=stage, elapsed_ns=elapsed, cpu_seconds=usage.ru_utime+usage.ru_stime,
            max_rss_bytes=usage.ru_maxrss if sys.platform == 'darwin' else usage.ru_maxrss*1024))
        return stdout


def compile_object(root, dest, args, stages, entry, symbol, *, source=None):
    source = source or dest/'program.vive'
    stages.run('core-check', [args.core_tools/'vive', 'check', source])
    generated = stages.run('core-to-c', [args.core_tools/'nativeC', 'export', source, entry, symbol])
    c = dest/'generated.c'
    c.write_text(generated)
    obj = dest/'generated.o'
    stages.run('clang-O2', [args.clang, '-std=c11', '-O2', '-fPIC', '-I', root/'core/runtime', '-c', c, '-o', obj])
    return dict(core_bytes=source.stat().st_size, c_bytes=c.stat().st_size, object_bytes=obj.stat().st_size)


def prepare_providers(root, args):
    os.environ['LAKE'] = shutil.which(args.lake) or args.lake
    core = root/'core'
    prepared = {
        'interpreted': (core/'.lake/build/lib/lean/Vive/Core/Declarations.olean').is_file(),
        'compiled': (core/'.lake/build/bin/declarations').is_file(),
    }
    setup = Stages()
    for engine, target in (('interpreted', 'Vive.Core.Declarations'), ('compiled', 'declarations')):
        setup.run(f'prepare-{engine}-provider', [args.lake, '-d', core, 'build', target])
    return prepared, setup.rows


def provider(root, directory, args):
    prepared, setup = prepare_providers(root, args)
    fixtures = FIXTURES if args.full else {'words': FIXTURES['words']}
    rows = []
    for fixture, config in fixtures.items():
        dependency = root/config['provider']
        source = root/config['source']
        entry = config['entry']
        for sample in range(args.rounds):
            controls = []
            for engine in (('compiled','interpreted') if sample%2 else ('interpreted','compiled')):
                dest = directory/f'{fixture}-{sample}-{engine}'
                dest.mkdir()
                stages = Stages()
                options = ['--core-query', engine, '--lake', args.lake]
                api = stages.run('query', [root/'surface/vive', 'core-api', dependency, *options])
                stages.run('emit', [root/'surface/vive', 'emit-core-export', source, '--core-library', dependency,
                    '--entry', entry, '--calls', 'inline', '--output', dest/'program.vive', *options])
                sizes = compile_object(root, dest, args, stages, 'surface_export', 'vive_timed')
                edit = stages.run('edit-inspect', [root/'surface/vive', 'edit', 'inspect', source,
                    '--entry', entry, '--core-library', dependency, *options])
                controls.append((json.loads(api), json.loads(edit), (dest/'generated.o').read_bytes()))
                rows.append(dict(fixture=fixture, engine=engine, round=sample, **sizes, stages=stages.rows))
            assert controls[0] == controls[1], fixture
    return dict(scope='Fresh public queries, provider-bound edit inspection, and source-to-object stages using installed Core tools. Lake prepares both provider query engines before their paired stages. Reported stage RSS is per child.',
                prepared_at_start=prepared, setup=setup, samples=rows)


def exports(root, directory, args):
    fixture = root/'surface/tests/export-groups'
    rows = []
    for family, source, names in [
        ('plain', fixture/'program.vive', ('square','small','doubled','classify')),
        ('modules', fixture/'modules/entry.vive', ('square','next')),
    ]:
        for calls in ('inline','shared'):
            for sample in range(args.rounds):
                controls = []
                for variant in (('bulk','separate') if sample%2 else ('separate','bulk')):
                    dest = directory/f'{family}-{calls}-{sample}-{variant}'
                    dest.mkdir()
                    products = dest/'exports'
                    stages = Stages()
                    stages.run('surface-exports', [root/'surface/vive','emit-core-exports',source,
                        '--bundle','--calls',calls,'--output-dir',products,
                        *[arg for name in names for arg in ('--entry',name)]])
                    manifest = json.loads((products/'manifest.json').read_text())
                    module = products/manifest['core_module']
                    stages.run('core-check',[args.core_tools/'vive','check',module])
                    cdir = dest/'c'
                    pairs = [(p['core_entry'], 'vive_group_'+p['entry']) for p in manifest['entries']]
                    native = args.core_tools/'nativeC'
                    if variant == 'bulk':
                        stages.run('export-many',[native,'export-many',module,cdir,*[a for pair in pairs for a in pair]])
                    else:
                        cdir.mkdir()
                        for entry,symbol in pairs:
                            (cdir/(symbol+'.c')).write_text(stages.run('export-'+entry,[native,'export',module,entry,symbol]))
                    generated = sorted(cdir.glob('*.c'))
                    library = dest/'group.so'
                    stages.run('link',[args.clang,'-std=c11','-O2','-shared','-fPIC','-I',root/'core/runtime',*generated,'-o',library])
                    controls.append([p.read_bytes() for p in generated])
                    rows.append(dict(family=family, calls=calls, variant=variant, round=sample, entries=len(names),
                        generated_c_bytes=sum(p.stat().st_size for p in generated), library_bytes=library.stat().st_size,
                        stages=stages.rows))
                assert controls[0] == controls[1], (family,calls)
    return dict(scope='Public bundled Surface emission, admission, separate or bulk C export, and one shared-library link per arm on the original scalar and imported module groups.',
                samples=rows)


def av1(root, directory, args):
    fixture = root/'surface/tests/libraries/borrowed-bytes/av1'
    costs = fixture/'costs'
    dependency = root/'ports/ffmpeg/av1_obu/header.vive'
    setup = Stages()
    interface = directory/'interface.json'
    interface.write_text(setup.run('declarations', [args.core_tools/'declarations',dependency]))
    rows = []
    for subject in ('core', 'ordinary-inline', 'lazy-shared', 'cpp', 'rust'):
        dest = directory/subject
        dest.mkdir()
        stages = Stages()
        output = dest/'program.vive'
        if subject == 'cpp':
            stages.run('clang++-O2', [args.cxx,'-std=c++17','-O2','-fPIC','-c',
                Path(__file__).with_name('av1_header.cpp'),'-o',dest/'generated.o'])
        elif subject == 'rust':
            stages.run('rustc-O2', [args.rustc,'--edition=2021','--crate-type=lib','-Copt-level=2','-Cpanic=abort',
                '--emit=obj','-o',dest/'generated.o',Path(__file__).with_name('av1_header.rs')])
        elif subject == 'core':
            lines = (costs/'control.vive').read_text().splitlines()
            lines[0] = 'import '+os.path.relpath(dependency,dest)
            output.write_text('\n'.join(lines)+'\n')
        else:
            storage,calls = subject.split('-')
            stages.run('surface-emit',[sys.executable,fixture/'emit.py',costs/'program.vive','--provider',dependency,
                '--interface',interface,'--entry','header','--storage',storage,'--calls',calls,'--output',output])
        sizes = (dict(object_bytes=(dest/'generated.o').stat().st_size) if subject in ('cpp','rust') else
                 compile_object(root,dest,args,stages,'surface_export','vive_source'))
        alias_probe = dest/'aliases'
        stages.run('link-alias-controls',[args.clang,'-std=c11','-O2',dest/'generated.o',fixture/'aliases.c','-o',alias_probe])
        stages.run('check-alias-controls',[alias_probe])
        exe = dest/'headers'
        stages.run('link',[args.clang,'-std=c11','-O2',dest/'generated.o',costs/'bench.c','-o',exe])
        samples = []
        for sample in range(args.rounds):
            # The original observer checks every output against the literal tape before timing.
            observed = json.loads(stages.run('observe',[exe,fixture/'headers.bin','32']))
            samples.append(dict(round=sample, **observed))
        rows.append(dict(subject=subject, **sizes, stages=stages.rows, runtime=samples))
    assert len({(sample['cases'],sample['checksum']) for row in rows for sample in row['runtime']}) == 1
    return dict(scope='Original 4,381 AV1 headers, public Core admission, and three qualified authored/lowering forms plus independently implemented C++ and Rust baselines. Every arm passes the same host alias and refusal controls. The internal Surface receiver is selected explicitly. Vive and C++ use Clang O2. Rust uses rustc opt-level 2.',
                setup=setup.rows, samples=rows)


def layouts(root, directory, args):
    tests = root/'surface/tests'
    conversions = tests/'conversions/program.vive'
    locals_source = tests/'temporary-words/lazy-locals/program.vive'
    rows = []
    for fixture, source, entries, variants in [
        ('conversion', conversions, ('widen','narrow','intermediate'), ('ordinary',)),
        ('locals', locals_source, ('assign','short','branch'), ('ordinary','temporary','lazy')),
    ]:
        checked = Checked(source.read_text())
        for entry in entries:
            for variant in variants:
                for calls in ('inline','shared'):
                    dest = directory/f'{fixture}-{entry}-{variant}-{calls}'
                    dest.mkdir()
                    options = dict(temporary_outputs=variant != 'ordinary', lazy_locals=variant == 'lazy')
                    program,_ = (emit_shared(checked,entry,**options) if calls == 'shared'
                                 else Emitter(checked,**options).program_export(entry))
                    (dest/'program.vive').write_text(program)
                    stages = Stages()
                    sizes = compile_object(root,dest,args,stages,'surface_export','vive_layout')
                    rows.append(dict(fixture=fixture, entry=entry, storage=variant, calls=calls, **sizes, stages=stages.rows))
    return dict(scope='Fresh checked Core, generated C and Clang O2 object sizes for widening, checked narrowing, intermediate arithmetic, loop-carried assignment, short circuit and branching. Each artifact is compiled once.', rows=rows)


def provider_edits(root, directory, args):
    """Replay the original fresh-process edit transaction, including rechecks."""
    corpus = root/'surface/authoring/provider-edits'
    tasks = json.loads((corpus/'tasks.json').read_text())
    if not args.full:
        tasks = {'ticket': tasks['ticket']}
    rows = []
    edited_clients = {}
    prepared, setup = prepare_providers(root, args)
    for fixture, task in tasks.items():
        for sample in range(args.rounds):
            treatments = [('checked','interpreted'), ('sources','interpreted'), ('sources','compiled')]
            if sample%2:
                treatments.reverse()
            outputs = []
            for recheck, engine in treatments:
                dest = directory/f'{fixture}-{sample}-{recheck}-{engine}'
                dest.mkdir()
                for source, target in task['files'].items():
                    shutil.copy(root/task['directory']/source,dest/target)
                stages = Stages()
                record = json.loads(stages.run('inspect-and-apply',
                    [sys.executable,corpus/'child.py',fixture,dest,recheck,engine]))
                outputs.append((dest/'client.vive').read_bytes())
                rows.append(dict(fixture=fixture, round=sample, recheck=recheck, engine=engine,
                    captures=record['captures'], editor_wall_ns=record['editor_wall_ns'],
                    editor_cpu_seconds=record['editor_cpu_seconds'], stages=stages.rows))
            assert len(set(outputs)) == 1, fixture
            edited_clients[fixture] = outputs[0].decode()
    return dict(scope='Fresh-process provider edits with dependency validation. Lake preparation precedes the measured transactions. Each treatment checks the same complete edited client.',
                prepared_at_start=prepared, setup=setup, edited_clients=edited_clients, samples=rows)


def terminal_sharing(root, directory, args):
    import importlib
    controls = importlib.import_module('surface.tests.resources.failure-scope.loops.controls')
    fixture = root/'surface/tests/resources/failure-scope/loops'
    rows = []
    for policy, cases in controls.corpus().items():
        case = next(row for row in cases if row['id'] == 'read-and-close-errors')
        provider = directory/(policy+'-provider.vive')
        provider.write_text(controls.baseline.model(case))
        setup = Stages()
        interface = directory/(policy+'-interface.json')
        interface.write_text(setup.run('declarations',[args.core_tools/'declarations',provider]))
        source = directory/(policy+'.vive')
        source.write_text(controls.scope_source(policy,'baseline'))
        for variant in ('explicit','duplicated','shared'):
            dest = directory/(policy+'-'+variant)
            dest.mkdir()
            stages = Stages()
            program = dest/'program.vive'
            if variant == 'explicit':
                stages.run('surface-emit',[root/'surface/vive','emit-core-export',fixture/f'manual-{policy}.vive',
                    '--core-library',provider,'--entry',case['entry'],'--calls','inline',
                    '--core-query','compiled','--lake',args.lake,'--output',program])
            else:
                stages.run('surface-emit',[sys.executable,fixture/'emit.py',source,'--provider',provider,
                    '--interface',interface,'--calls','inline','--entry',case['entry'],'--output',program,
                    *(['--share-terminals'] if variant=='shared' else [])])
            sizes = compile_object(root,dest,args,stages,'surface_export','vive_terminals')
            rows.append(dict(policy=policy, variant=variant, case=case['id'], **sizes, stages=stages.rows))
    return dict(scope='One literal reader-loop history per cleanup policy. Compare manual cleanup and the original terminal-sharing receiver through normal Core admission and Clang O2 object generation.', rows=rows)


def slot_pressure(root, directory, args):
    import importlib
    from surface.compiler.core_calls import CoreLibrary
    from surface.compiler.frontend import Diagnostic
    from surface.compiler.modules import load
    transform = importlib.import_module('surface.tests.temporary-words.terminal-drops.transform')
    fixture = root/'surface/tests/temporary-words/slot-budget/peer'
    provider = fixture/'provider.vive'
    setup = Stages()
    interface = json.loads(setup.run('declarations',[args.core_tools/'declarations',provider]))
    rows = []
    for name in ('retained-14','retained-15','retained-16','two-owner/discarded'):
        source = fixture/(name+'.vive')
        for storage in ('ordinary','lazy','terminal'):
            dest = directory/(source.stem+'-'+storage)
            dest.mkdir()
            checked = load(source, CoreLibrary(provider,interface,dest))
            options = dict(temporary_outputs=storage!='ordinary',lazy_locals=storage=='lazy')
            start = perf_counter_ns()
            try:
                core,mapping = Emitter(checked,**options).program_export('run')
            except Diagnostic as error:
                if error.code != 'S_LIMIT':
                    raise
                rows.append(dict(fixture=name, storage=storage, admitted=False, diagnostic=error.record(),
                                 lowering_ns=perf_counter_ns()-start))
                continue
            removed = 0
            if storage == 'terminal':
                core,mapping,removed = transform.omit_terminal_word_drops(core,mapping)
            lower_ns = perf_counter_ns()-start
            (dest/'program.vive').write_text(core)
            stages = Stages()
            sizes = compile_object(root,dest,args,stages,'surface_export','vive_slots')
            locals_count = sum(len(line.split())-1 for line in core.splitlines() if line.strip().startswith('locals '))
            rows.append(dict(fixture=name, storage=storage, admitted=True, locals=locals_count,
                removed_terminal_word_drops=removed, lowering_ns=lower_ns, **sizes, stages=stages.rows))
    return dict(scope='Original 14-, 15- and 16-owner slot-pressure sources plus the discarded two-owner case. Measure admission, generated locals and ordinary, lazy and terminal-drop artifact sizes.',rows=rows)


def byte_batch(root, directory, args):
    import importlib
    entries = importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.batch.check').ENTRIES
    fixture = root/'surface/tests/libraries/borrowed-bytes/av1'
    source = fixture/'program.vive'
    provider = root/'ports/ffmpeg/av1_obu/header.vive'
    rows = []
    for storage,calls in [('ordinary','inline'),('lazy','shared')]:
        for sample in range(args.rounds):
            controls = []
            for variant in (('group','separate') if sample%2 else ('separate','group')):
                dest = directory/f'{storage}-{calls}-{sample}-{variant}'
                dest.mkdir()
                stages = Stages()
                interface = dest/'interface.json'
                interface.write_text(stages.run('declarations',[args.core_tools/'declarations',provider]))
                products = dest/'products'
                common = ['--provider',provider,'--interface',interface,'--storage',storage,'--calls',calls]
                if variant == 'group':
                    stages.run('group-emit',[sys.executable,fixture/'batch/emit.py',source,*common,
                        '--output-dir',products,*[a for entry in entries for a in ('--entry',entry)]])
                else:
                    products.mkdir()
                    for entry in entries:
                        stages.run('emit-'+entry,[sys.executable,fixture/'emit.py',source,*common,
                            '--entry',entry,'--output',products/(entry+'.vive')])
                objects = []
                generated = []
                for entry in entries:
                    build = dest/entry
                    build.mkdir()
                    symbol = 'vive_window' if entry == 'window' else 'vive_source'
                    objects.append(dict(entry=entry, **compile_object(root,build,args,stages,'surface_export',
                                        symbol,source=products/(entry+'.vive'))))
                    generated.append((build/'generated.c').read_bytes())
                controls.append(generated)
                rows.append(dict(storage=storage,calls=calls,round=sample,variant=variant,objects=objects,stages=stages.rows))
            assert controls[0] == controls[1], (storage,calls)
    return dict(scope='All five original borrowed-byte exports, one real provider query per treatment, and separate versus grouped checking. Compare matched C for ordinary inline and lazy shared forms.',samples=rows)
