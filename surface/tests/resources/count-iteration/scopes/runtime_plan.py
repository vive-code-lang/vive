"""Finite primary R2 command plan. Construction never launches a process."""
from pathlib import Path


def build(r, latch):
    root = r.root; core = root / 'core/.lake/build/bin'; specs = []
    def add(label, kind, argv, **facts):
        specs.append(dict(label=label, kind=kind, argv=list(map(str, argv)), **facts))
    def snapshot(label, path, subject, **facts):
        add(label + '-check', 'admit', [core / 'vive', 'check', path], **facts)
        add(label + '-snapshot', 'snapshot', [core / 'declarations', '--snapshot', path],
            path=str(path), subject=subject, **facts)
    def options(kind):
        return ['--core-library', r.providers[kind], '--lake', r.tools['lake'], '--core-query', 'compiled']
    surface = [r.tools['python'], root / 'surface/vive']
    add('cc-version', 'version', [r.tools['cc'], '--version'])
    add('lean-version', 'version', [r.tools['lake'], 'env', 'lean', '--version'], cwd=str(root / 'core'))
    for kind, provider in r.providers.items():
        snapshot(kind + '-before', provider, 'provider', provider=kind)
    for source in r.sources:
        common = [source['path'], *options(source['provider'])]
        add(source['id'] + '-Source-check', 'Source-check', [*surface, 'check', *common], source=source['id'])
        add(source['id'] + '-API', 'api', [*surface, 'api', *common], source=source['id'])
    for script in r.scripts.values():
        snapshot(script['id'], script['path'], 'script', script=script['id'], provider=script['kind'])
    for unit in r.units:
        ident = unit['id']; directory = unit['directory']; source = unit['source']
        add(ident + '-emit', 'emit', [*surface, 'emit-core-export', source['path'], '--entry', unit['entry'],
            '--calls', unit['style'], '--export-name', 'surface_export', '--output', unit['core'],
            '--map', directory / 'source-map.json', *options(source['provider'])], unit=ident)
        snapshot(ident, unit['core'], 'client', unit=ident)
        for group in unit['groups']:
            label = ident + '-' + group['script']['id']
            snapshot(label, group['path'], 'projection', unit=ident, group=group['script']['id'], project=True)
            add(label + '-Reference', 'Reference', [r.tools['lake'], 'env', 'lean', '--run', root / latch.REFERENCE,
                group['path'], 'surface_export', *(','.join(map(str, row['inputs'])) for row in group['rows'])],
                cwd=str(root / 'core'), unit=ident, group=group['script']['id'])
        export = [core / 'nativeC', 'export', unit['core'], 'surface_export', 'vive_r2_entry']
        for category, granted in [('missing', None), ('Surface-path', source['path']), ('generated-Core', unit['core'])]:
            add(ident + '-' + category + '-denied', 'grant-denial',
                [*export, *(['--trust-foreign-module', granted] if granted else [])], unit=ident, category=category)
        add(ident + '-export', 'export', [*export, '--trust-foreign-module', r.providers[source['provider']]], unit=ident)
        for mode, flags in latch.MODES.items():
            binary = directory / (mode + '.bin')
            add(ident + '-' + mode + '-build', 'build', [r.tools['cc'], '-std=c11', *flags,
                '-Werror=implicit-function-declaration', '-Werror=incompatible-pointer-types',
                '-DVIVE_OBSERVER_REPORT', '-DVIVE_R2_INPUT_WORDS=' + str(unit['arity']),
                '-I', root / 'core/runtime', directory / 'generated.c', r.transport, r.observer, '-o', binary],
                unit=ident, binary=str(binary))
            for index, row in enumerate(unit['rows']):
                add(ident + '-' + mode + '-' + row['id'], 'native',
                    [binary, *r.codec.native_arguments(row)], unit=ident, case=row['id'], mode=mode,
                    binary=str(binary), retire=index == len(unit['rows']) - 1)
    for kind, provider in r.providers.items():
        snapshot(kind + '-after', provider, 'provider', provider=kind)
    if len(specs) != len({s['label'] for s in specs}):
        raise ValueError('duplicate primary actor identity')
    counts = {kind: sum(s['kind'] == kind for s in specs) for kind in {s['kind'] for s in specs}}
    expected = dict(version=2, **{'Source-check': 18}, api=18, emit=48, admit=178, snapshot=178,
                    Reference=112, **{'grant-denial': 144}, export=48, build=144, native=468)
    if counts != expected or len(specs) != 1358:
        raise ValueError('changed finite39/48-export primary command coverage')
    return specs, counts
