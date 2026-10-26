"""Apply the frozen resource forms to the independent checked MPEG-4 encoder."""
import argparse
import importlib.util
import json
import re
import subprocess
import tempfile
from pathlib import Path

import tiktoken

SOURCE = 'd857e378f3ed3dfe55671739db659902c1de56ca'
FORMS = '9f6f6f58882aac311e2981fc0d569d793bb5f4f4'
COMPILER = '4f0088599786dac617866c53603416c915ac46da'
FORM_DIR = 'ports/ffmpeg/authoring/resource-forms'
ENCODE = 'ports/ffmpeg/encode'
PROCEDURE = re.compile(r'^proc (\w+) in ([^\n]+)\n.*?^end$', re.M | re.S)


def count(source):
    return {'bytes': len(source.encode()), **{name: len(tiktoken.get_encoding(name).encode(source))
            for name in ('o200k_base', 'cl100k_base')}}


def git_file(repo, rev, path):
    return subprocess.check_output(['git', '-C', repo, 'show', f'{rev}:{path}']).decode()


def authored_source(module, forms, tool):
    decls = '\n'.join(line for line in module.splitlines()
                      if line.startswith(('resource ', 'private foreign trusted nounwind '))) + '\n'
    covered = {'acquire': [], 'consume': []}
    uncovered = {}

    def replace(proc):
        signature = re.fullmatch(r'(\w+)(\??):(\w+) ok .+ err .+', proc[2])
        leaves = re.findall(r'^  call (\w+) ', proc[0], re.M)
        if signature and len(leaves) == 1:
            slot, vacant, ty = signature.groups()
            kind = 'acquire' if vacant else 'consume'
            form = f'{kind} {proc[1]} {slot}{vacant}:{ty} via {leaves[0]}'
            try:
                expansion = tool.expand(decls + form, forms)
            except ValueError:
                expansion = None
            if expansion == decls + proc[0]:
                covered[kind].append(proc[1])
                return form
        uncovered[proc[1]] = proc[0]
        return proc[0]

    authored = PROCEDURE.sub(replace, module)
    assert tool.expand(authored, forms) == module
    return authored, covered, uncovered


def measure(repo, work, bin_dir, cc):
    work.mkdir(parents=True, exist_ok=True)
    module = git_file(repo, SOURCE, f'{ENCODE}/codec.vive')
    driver = git_file(repo, SOURCE, f'{ENCODE}/driver.vive')
    definitions = git_file(repo, FORMS, f'{FORM_DIR}/forms.txt')
    engine = work / 'forms.py'
    engine.write_text(git_file(repo, FORMS, f'{FORM_DIR}/forms.py'))
    spec = importlib.util.spec_from_file_location('encoder_forms', engine)
    tool = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(tool)
    forms = tool.contracts(definitions)
    authored, covered, uncovered = authored_source(module, forms, tool)
    (work / 'authored-codec.vive').write_text(authored)

    # Group the uncovered wrappers that return the same word inside a different typed owner on both exits.
    retags = {}
    for name, body in uncovered.items():
        proc = PROCEDURE.fullmatch(body)
        sig = re.fullmatch(r'(\w+):(\w+) (\w+)\?:(\w+) ok \3 err \3', proc[2])
        if sig:
            words = re.findall(rf'^  unpack {sig[1]} (\w+)$', body, re.M)
            if len(words) == 1 and body.count(f'  pack {sig[3]} {words[0]}\n') == 2:
                retags[name] = body

    rejected = {}
    for name, form in {
        'retained_handle_on_unref': 'consume wrong held:SentFrame via raw_frame_unref',
        'multiword_retry_owner': 'acquire wrong retry?:RetryFrame via raw_frame',
        'additional_live_encoder_input': 'acquire wrong encoder?:Mpeg4Encoder via raw_encoder',
    }.items():
        try:
            tool.expand(module + '\n' + form + '\n', forms)
        except ValueError as exc:
            rejected[name] = str(exc)
        else:
            raise AssertionError(f'{name} unexpectedly expanded')

    runtime = work / 'runtime'
    runtime.mkdir(exist_ok=True)
    paths = subprocess.check_output(['git', '-C', repo, 'ls-tree', '-r', '--name-only', COMPILER, 'core/runtime'], text=True)
    for path in paths.splitlines():
        if path.endswith('.h'):
            (runtime / Path(path).name).write_text(git_file(repo, COMPILER, path))
    flags = {'optimized': [], 'sanitized': ['-fsanitize=address,undefined', '-fno-sanitize-recover=all',
                                            '-fno-omit-frame-pointer']}
    code = {}
    objects = {}
    checked = {}
    for arm, text in [('baseline', module), ('candidate', tool.expand(authored, forms))]:
        d = work / arm
        d.mkdir(exist_ok=True)
        (d / 'codec.vive').write_text(text)
        (d / 'driver.vive').write_text(driver)
        checked[arm] = subprocess.check_output([bin_dir / 'vive', 'check', 'driver.vive'], cwd=d, text=True).strip()
        export = [bin_dir / 'nativeC', 'export', 'driver.vive', 'encode_mpeg4', 'vive_encode_mpeg4']
        for grant in ([], ['--trust-foreign-module', 'driver.vive']):
            denial = subprocess.run(export + grant, cwd=d, capture_output=True)
            assert denial.returncode and not denial.stdout and b'requires host trust' in denial.stderr
        code[arm] = subprocess.check_output(export + ['--trust-foreign-module', 'codec.vive'], cwd=d)
        (d / 'driver.c').write_bytes(code[arm])
        (work / 'emitted.c').write_bytes(code[arm])
        objects[arm] = {}
        for mode, extra in flags.items():
            obj = d / (mode + '.o')
            subprocess.run([cc, '-std=c11', '-O3', '-fPIC', '-I', runtime, *extra, '-c', 'emitted.c', '-o', obj],
                           cwd=work, check=True)
            objects[arm][mode] = obj.read_bytes()
    assert code['baseline'] == code['candidate']
    assert objects['baseline'] == objects['candidate']
    native_declared = set(re.findall(r'^private foreign trusted nounwind proc \w+ c (ve_\w+) ', module, re.M))
    native_emitted = set(re.findall(r'^extern bool (ve_\w+)\(', code['baseline'].decode(), re.M))
    return {
        'source_revision': SOURCE, 'forms_revision': FORMS, 'compiler_revision': COMPILER,
        'scope': 'source and code generation; no media run',
        'encoding_note': 'Entire files include comments; isolated uncovered bodies joined by a blank line and final newline.',
        'counts': {'codec_baseline': count(module), 'codec_authored': count(authored), 'scheduler_driver': count(driver),
                   'codec_plus_driver_baseline': count(module + driver), 'codec_plus_driver_authored': count(authored + driver),
                   'uncovered_bodies_only': count('\n\n'.join(uncovered.values()) + '\n'),
                   'same_handle_on_both_exits_only': count('\n\n'.join(retags.values()) + '\n'),
                   'existing_library_forms': count(definitions)},
        'matches': covered, 'uncovered': list(uncovered), 'same_handle_on_both_exits': list(retags),
        'rejected_form_uses': rejected,
        'qualification': {'ordinary_codec_byte_identical': True, 'checked': checked,
                          'wrong_or_absent_foreign_grant_rejected': True,
                          'generated_c_byte_identical': True, 'generated_c_bytes': len(code['baseline']),
                          'foreign_leaves_declared': len(native_declared), 'foreign_leaves_emitted': len(native_emitted),
                          'foreign_leaves_unreachable_from_scheduler': sorted(native_declared - native_emitted),
                          'object_byte_identical': {mode: len(obj) for mode, obj in objects['baseline'].items()},
                          'cc': subprocess.check_output([cc, '--version'], text=True).splitlines()[0]},
    }


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo', type=Path, default=Path(__file__).resolve().parents[5])
    p.add_argument('--bin-dir', type=Path, help='vive and nativeC from the declared compiler revision')
    p.add_argument('--cc', default='cc')
    p.add_argument('--work', type=Path, help='keep generated source, C and objects in this directory')
    p.add_argument('--report', type=Path)
    args = p.parse_args()
    repo = args.repo.resolve()
    bins = (args.bin_dir or repo / '.research-cache/ffmpeg/releases' / COMPILER / 'core/.lake/build/bin').resolve()
    with tempfile.TemporaryDirectory(prefix='vive-encode-forms-') as tmp:
        result = measure(repo, (args.work or Path(tmp)).resolve(), bins, args.cc)
    report = json.dumps(result, indent=2) + '\n'
    if args.report:
        args.report.write_text(report)
    else:
        print(report, end='')
