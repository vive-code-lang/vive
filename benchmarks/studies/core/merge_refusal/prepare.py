"""Issue the historical private merge and build its measured C treatments and controls."""
from pathlib import Path
import re
import subprocess

from benchmarks.toolchain_sources import prepare_core, restore_program

HERE = Path(__file__).resolve().parent
SOURCE = 'a7882e0040c2f4d209a5f358bce3612c9b83d30f'
BASE = '8de22534d57782466f40c3b306ffcbbdb7df5191'
OUTLINE = '4026d0cb3227ce8b2f9342dbdb1a0f324e0b8fb7'
RELEASE = '90b92d24802e6c6ef1f4f09d344b69e6c7041478'
BEFORE = 'b5df8260c36f9208b1617c1a51c9fc84aace0bed'
AFTER = 'c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd'
ENTRY = 'core/bench/algorithms/stable.vive'


def emit(core, program):
    issuer = core / '.lake/build/bin/nativeC'
    if not issuer.is_file():
        subprocess.run(['lake', 'build', 'nativeC'], cwd=core, check=True)
    return subprocess.check_output([issuer, 'export', program, 'stable_run', 'vive_stable'], cwd=core, text=True)


def snapshot(unit, checked):
    start = unit.index('static __attribute__((noinline)) bool ' + checked + '(')
    end = unit.index('\n}', start) + 2
    function = unit[start:end]
    mark = function.index(' {\n') + 3
    body = function[mark:]
    declarations = ''
    for slot in (1, 2):
        owner = f'(*a{slot})'
        body = body.replace(owner + '.data', f'd{slot}').replace(owner + '.len', f'n{slot}')
        declarations += f'  uint64_t *const d{slot}={owner}.data; const size_t n{slot}={owner}.len;\n'
    return unit[:start] + function[:mark] + declarations + body + unit[end:]


def issued_product(source, role):
    signature = (r'^static inline bool (vv_p_\d+)\(vv_buffer \*restrict a0, vv_owner \*restrict a1, '
                 r'vv_owner \*restrict a2, ([^)]*)\) \{$')
    [match] = re.finditer(signature, source, re.MULTILINE)
    worker, parameters = match.groups()
    checked = worker + '_checked'
    if role == 'inline':
        source = source.replace('static __attribute__((noinline)) bool ' + checked,
                                'static inline __attribute__((always_inline)) bool ' + checked)
    elif role == 'snapshot':
        source = snapshot(source, checked)
    elif role == 'after-guarded':
        stop = source.index('\n}', match.end())
        body = source[match.end():stop]
        fallback = '  return ' + checked + '('
        guard = '  if (a3 < a4 && a4 < a5 && a4 >= (*a1).len) return false;\n'
        source = source[:match.end()] + body.replace(fallback, guard + fallback) + source[stop:]
    wrapper = (HERE / 'support.c').read_text().replace('vv_p_4', worker)
    for name, parameter in zip(('first', 'middle', 'end'), parameters.split(', ')):
        if '*' not in parameter:
            wrapper = wrapper.replace('&' + name, name)
    return source + wrapper


def symbols(obj):
    lines = subprocess.check_output(['nm', '-S', '--defined-only', obj], text=True).splitlines()
    return {fields[-1]: int(fields[1], 16) for line in lines if len(fields := line.split()) == 4
            and (fields[-1] == 'call_merge' or fields[-1].endswith('_checked'))}


def build(args, roles):
    build_dir = args.cache / 'products'
    build_dir.mkdir(parents=True, exist_ok=True)
    flags = ['-O3', '-march=' + args.arch]
    host = build_dir / 'host.o'
    subprocess.run([args.cc, *flags, '-std=c11', '-c', HERE/'host.c', '-o', host], check=True)
    historical = set(roles) & {'baseline', 'outlined', 'inline', 'snapshot'}
    old_program = (restore_program(args.repo, SOURCE, ENTRY, args.cache/'programs/storage')
                   if historical or 'before' in roles or args.verify_first_outline else None)
    releases = {'baseline': (BASE, args.baseline_core), 'outlined': (RELEASE, args.release_core),
                'before': (BEFORE, args.before_core), 'after': (AFTER, args.core)}
    bodies, cores, binaries, sizes = {}, {}, {}, {}
    for role in roles:
        obj = build_dir/(role+'.o')
        link_inputs = [obj]
        if role == 'cpp':
            subprocess.run([args.cxx, *flags, '-std=c++20', '-c', HERE/'control.cpp', '-o', obj], check=True)
        elif role == 'rust':
            library = build_dir/'libmerge_rust.a'
            link_inputs = [library, '-lpthread', '-ldl', '-lm']
            subprocess.run([args.rustc, '--edition=2021', '--crate-type=staticlib', '-Copt-level=3',
                            '-Cpanic=abort', '-Ctarget-cpu='+args.arch, HERE/'control.rs',
                            f'--emit=obj={obj},link={library}'], check=True)
        else:
            selection = {'inline': 'outlined', 'snapshot': 'outlined', 'after-guarded': 'after'}.get(role, role)
            if selection not in bodies:
                revision, ready = releases[selection]
                core = ready or prepare_core(args.repo, args.cache, revision)
                program = (restore_program(args.repo, SOURCE, ENTRY, args.cache/'programs/core', unified=True)
                           if selection == 'after' else old_program)
                bodies[selection], cores[selection] = emit(core, program), core
            unit = build_dir/(role+'.c')
            unit.write_text(issued_product(bodies[selection], role))
            subprocess.run([args.cc, *flags, '-std=c11', '-I', cores[selection]/'runtime',
                            '-c', unit, '-o', obj], check=True)
        binary = build_dir/role
        subprocess.run([args.cc, host, *link_inputs, '-o', binary], check=True)
        binaries[role], sizes[role] = binary, symbols(obj)
    same_outline = None
    if args.verify_first_outline:
        early = args.outline_core or prepare_core(args.repo, args.cache, OUTLINE)
        released = bodies.get('outlined')
        if released is None:
            release = args.release_core or prepare_core(args.repo, args.cache, RELEASE)
            released = emit(release, old_program)
        same_outline = emit(early, old_program) == released
        if not same_outline:
            raise ValueError('The two original outlined issuers produced different stable-sort C')
    return binaries, sizes, same_outline
