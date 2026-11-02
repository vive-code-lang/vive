"""Replace either checked procedure in the combined pthread product while holding the host fixed."""
import re
import subprocess

from benchmarks.studies.core.resources.issuer import elf


def compile_object(cc, flags, unit, obj, headers):
    subprocess.run([cc, '-std=c11', '-pthread', *flags, '-ffunction-sections', '-fdata-sections',
                    '-I', headers, '-c', unit, '-o', obj], check=True)


def restore_dispatch(before, after, target):
    pattern = re.compile(r'^static inline bool vv_p_0\([^;{]*\) \{.*?^\}', re.MULTILINE | re.DOTALL)
    earlier = pattern.search(before.read_text()).group()
    source = after.read_text()
    later = pattern.search(source).group()
    target.write_text(source.replace(later, earlier, 1))
    return sum(a != b for a, b in zip(earlier.splitlines(), later.splitlines(), strict=True))


def linked(folder, name, flags, cc, inputs, jobs):
    app = folder / name
    subprocess.run([cc, '-std=c11', '-pthread', *flags, '-ffunction-sections', '-fdata-sections',
                    '-Wl,--gc-sections', '-Wl,--strip-all', '-Wl,-Map,' + str(app.with_suffix('.map')),
                    *inputs, '-o', app], check=True)
    for seed, flag, expected in jobs:
        if subprocess.check_output([app, seed, flag], text=True).strip() != expected:
            raise ValueError(f'{name} changed the complete request/reply outcome')
    return app


def measure(out, cores, provider, client, cc, modes, jobs):
    result = {}
    for mode, flags in modes.items():
        folder = out / 'crossed' / mode
        folder.mkdir(parents=True, exist_ok=True)
        objects = {}
        sections = {}
        for role, core in cores.items():
            for unit in ('paired', 'query'):
                obj = folder / (role + '-' + unit + '.o')
                compile_object(cc, flags, out / role / (unit + '.c'), obj, core / 'runtime')
                objects[role, unit] = obj
                if mode == 'speed':
                    sections[role + '-' + unit] = {k: v for k, v in elf(obj)['section_bytes'].items()
                                                    if k == '.text' or k.startswith('.text.')}
        common = []
        for source in (client, provider):
            obj = folder / (source.stem + '.o')
            compile_object(cc, flags, source, obj, provider.parent)
            common.append(obj)
        rows = {}
        for paired in cores:
            for query in cores:
                name = paired + '-' + query
                app = linked(folder, name, flags, cc, [objects[paired, 'paired'], objects[query, 'query'], *common], jobs)
                product = elf(app)
                rows[name] = {'text_bytes': product['text_bytes'], 'elf_bytes': product['file_bytes'],
                              'matches_stock': app.read_bytes() == (out / paired / mode).read_bytes()
                              if paired == query else None}
        restored = folder / 'restored-paired.c'
        changes = restore_dispatch(out / 'before/paired.c', out / 'after/paired.c', restored)
        obj = restored.with_suffix('.o')
        compile_object(cc, flags, restored, obj, cores['after'] / 'runtime')
        app = linked(folder, 'restored-dispatch', flags, cc, [obj, objects['after', 'query'], *common], jobs)
        product = elf(app)
        result[mode] = {'cells': rows, 'units': sections, 'restored_dispatch': {
            'changed_worker_lines': changes, 'elf_bytes': product['file_bytes'], 'text_bytes': product['text_bytes'],
            'matches_before_image': app.read_bytes() == (out / 'before' / mode).read_bytes()}}

    return result
