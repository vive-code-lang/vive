"""Linux ELF observation helpers for the bounded compact-layout receiver."""
import json
from pathlib import Path
import re


def require(value, message):
    if not value:
        raise ValueError(message)


def consumer_appendix(text, bindings):
    """Add observations to the existing generated-header numerical consumer."""
    prelude = '''#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
static int image(struct dl_phdr_info *info, size_t size, void *data) {
    (void)size; (void)data;
    if (info->dlpi_name[0]) printf("IMAGE\\t%s\\n",info->dlpi_name);
    return 0;
}
'''
    # The callback needs declarations before use; consumer already includes stdio.
    prelude = prelude.replace('#include <link.h>', '#include <link.h>\n#include <stdio.h>')
    lines = ['Dl_info info;']
    for entry, binding in bindings.items():
        symbol = binding['symbol']
        lines += [f'CHECK(dladdr((void *)&{symbol},&info)!=0);',
                  f'printf("FN\\t{entry}\\t%llu\\t%s\\t%s\\n",(unsigned long long)(uintptr_t)&{symbol},info.dli_fname,info.dli_sname?info.dli_sname:"");']
    lines += ['dl_iterate_phdr(image,NULL);', 'FILE *maps=fopen("/proc/self/maps","r");CHECK(maps!=NULL);',
              'char line[4096];while(fgets(line,sizeof(line),maps))printf("MAP\\t%s",line);CHECK(!ferror(maps));CHECK(fclose(maps)==0);']
    require(text.count('return 0;\n}') == 1, 'consumer terminal selector changed')
    return prelude + text.replace('return 0;\n}', '\n'.join(lines) + '\nreturn 0;\n}')


def runtime(stdout, library, bindings, metadata):
    rows, functions, images, maps = [], {}, [], []
    for line in stdout.splitlines():
        if line.startswith('FN\t'):
            _, entry, address, path, symbol = line.split('\t'); functions[entry] = dict(address=int(address), path=path, symbol=symbol)
        elif line.startswith('IMAGE\t'): images.append(line.split('\t', 1)[1])
        elif line.startswith('MAP\t'): maps.append(line.split('\t', 1)[1])
        else: rows.append(json.loads(line))
    require(set(functions) == set(bindings), 'missing function identity observation')
    for entry, value in functions.items():
        require(Path(value['path']).resolve() == library.resolve() and value['symbol'], 'loaded function identity/path differs')
    relevant = [line for line in maps if line.split(maxsplit=5)[-1] == str(library)]
    require(relevant and all(not ('w' in line.split()[1] and 'x' in line.split()[1]) for line in relevant), 'missing library mapping or writable executable mapping')
    require(all('x' not in line.split()[1] for line in maps if line.endswith('[stack]')), 'executable actual stack')
    ranges = [(int(line.split()[0].split('-')[0], 16), int(line.split()[0].split('-')[1], 16), line.split()[1], int(line.split()[2], 16)) for line in relevant]
    base = min(start for start, _, _, offset in ranges if offset == 0)
    protected = {}
    for name in ('.dynamic', '.got', '.got.plt'):
        if name in metadata['sections']:
            section = metadata['sections'][name]; start = base + section['address']; end = start + section['bytes']
            readonly = sum(max(0, min(end, hi) - max(start, lo)) for lo, hi, permissions, _ in ranges if 'w' not in permissions)
            protected[name] = dict(bytes=section['bytes'], readonly_mapped_bytes=readonly, relro_bytes=metadata['relro_sections'][name])
    names = sorted(functions)
    partition = [[a, b] for i, a in enumerate(names) for b in names[i:] if functions[a]['address'] == functions[b]['address']]
    return rows, dict(functions=functions, equality_partition=partition, protected_dynamic_sections=protected, loaded_images=sorted(set(images)), maps=maps, library_maps=relevant,
                      readonly_executable_mappings=[line for line in relevant if 'x' in line.split()[1] and 'w' not in line.split()[1]])


def inspect(path, label, run, readelf):
    raw = {name: run(label + '-' + name, [readelf, '-W', flag, path]).stdout for name, flag in
           [('headers', '-h'), ('segments', '-l'), ('sections', '-S'), ('dynamic', '-d'), ('symbols', '--dyn-syms'), ('versions', '-V'), ('relocations', '-r')]}
    segments = []
    for line in raw['segments'].splitlines():
        part = line.split()
        if len(part) >= 8 and part[0] in ('LOAD', 'GNU_STACK', 'GNU_RELRO'):
            segments.append(dict(kind=part[0], offset=int(part[1], 16), address=int(part[2], 16), file_bytes=int(part[4], 16), memory_bytes=int(part[5], 16), flags=''.join(part[6:-1]), alignment=part[-1]))
    require(any(s['kind'] == 'LOAD' for s in segments), 'ELF LOAD inspection failed')
    require(all(not ('W' in s['flags'] and 'E' in s['flags']) for s in segments if s['kind'] == 'LOAD'), 'writable executable LOAD')
    stack = [s['flags'] for s in segments if s['kind'] == 'GNU_STACK']; require(len(stack) == 1 and 'E' not in stack[0], 'missing/nonconforming GNU_STACK')
    sections = {}
    for line in raw['sections'].splitlines():
        match = re.match(r'\s*\[\s*\d+\]\s+(\S+)\s+(\S+)\s+([0-9a-fA-F]+)\s+([0-9a-fA-F]+)\s+([0-9a-fA-F]+)\s+', line)
        if match:
            name, kind, address, offset, size = match.groups(); sections[name] = dict(kind=kind, address=int(address, 16), offset=int(offset, 16), bytes=int(size, 16))
    symbols = []
    for line in raw['symbols'].splitlines():
        fields = line.split()
        if len(fields) >= 8 and fields[0].endswith(':') and fields[0][:-1].isdigit():
            symbols.append(dict(name=fields[7], type=fields[3], binding=fields[4], visibility=fields[5], defined=fields[6] != 'UND'))
    relocations = []
    for line in raw['relocations'].splitlines():
        fields = line.split()
        if len(fields) >= 3 and fields[2].startswith('R_'):
            relocations.append([fields[2], fields[4] if len(fields) >= 5 else None])
    relro_sections = {name: sum(max(0, min(section['address'] + section['bytes'], segment['address'] + segment['memory_bytes']) - max(section['address'], segment['address'])) for segment in segments if segment['kind'] == 'GNU_RELRO') for name, section in sections.items() if name in ('.dynamic', '.got', '.got.plt')}
    rodata = sections.get('.rodata'); rodata_rx = bool(rodata and any(s['kind'] == 'LOAD' and 'E' in s['flags'] and s['address'] <= rodata['address'] < s['address'] + s['memory_bytes'] for s in segments))
    return dict(raw=raw, segments=segments, stack=stack[0], relro=any(s['kind'] == 'GNU_RELRO' and s['memory_bytes'] > 0 for s in segments), sections=sections,
                dynamic_symbols=sorted(symbols, key=lambda s: json.dumps(s, sort_keys=True)), needed=re.findall(r'\(NEEDED\).*\[(.*?)\]', raw['dynamic']),
                soname=(re.findall(r'\(SONAME\).*\[(.*?)\]', raw['dynamic']) or [path.name])[0], version_names=sorted(re.findall(r'Name:\s+(\S+)', raw['versions'])),
                binding_flags=[line.strip().split(')', 1)[-1].strip() for line in raw['dynamic'].splitlines() if re.search(r'\((?:FLAGS|FLAGS_1|BIND_NOW)\)', line)],
                relocations=sorted(relocations), plt_got={n: v for n, v in sections.items() if '.plt' in n or '.got' in n}, readonly_data_executable=rodata_rx, relro_sections=relro_sections)


def compare(before, after):
    for key in ('dynamic_symbols', 'needed', 'version_names', 'binding_flags', 'relocations'):
        require(before[key] == after[key], 'ELF dynamic contract changed: ' + key)
    require(before['relro_sections'] == after['relro_sections'], 'key dynamic-section RELRO coverage changed')
    require(before['stack'] == after['stack'] and (not before['relro'] or after['relro']), 'stack/RELRO weakened')


def package_licenses(path, label, run, pacman):
    """Read the installed Arch package inventory; missing text remains explicit."""
    result = run(label + '-owner', [pacman, '-Qo', path], expected=(0, 1))
    owners = re.findall(r' is owned by (\S+) (.+)$', result.stdout, re.M)
    records = []
    for index, (package, version) in enumerate(owners):
        listing = run(label + '-files-' + str(index), [pacman, '-Ql', package]).stdout.splitlines()
        paths = [line.split(' ', 1)[1] for line in listing if line.startswith(package + ' ')]
        candidates = [p for p in paths if '/usr/share/licenses/' in p or re.search(r'/(?:copying|copyright|license)(?:[./_-]|$)', p, re.I)]
        licenses = sorted({Path(p) for p in candidates if Path(p).is_file()})
        info = run(label + '-info-' + str(index), [pacman, '-Qi', package]).stdout
        actual_version = re.search(r'^Version\s*:\s*(.+)$', info, re.M)
        declared = re.search(r'^Licenses\s*:\s*(.+)$', info, re.M)
        require(actual_version is not None and actual_version[1] == version, 'package owner/version changed')
        records.append(dict(backend='pacman', package=package, version=version,
                            declared_licenses=declared[1] if declared else None, ownership_query_exit=result.returncode,
                            listed_license_candidates=candidates, package_license_directory='/usr/share/licenses/' + package,
                            package_license_directory_exists=Path('/usr/share/licenses', package).exists(),
                            license_text_status='installed-text-inventoried' if licenses else 'MISSING-installed-license-text', license_paths=licenses))
    return records
