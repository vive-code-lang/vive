"""Invoke one original source tree's native builder in an isolated interpreter."""
import argparse
import importlib.util
import json
import re
import subprocess
import sys
from pathlib import Path


def collections(args, compiler, runtime):
    optimizer = args.view / 'core/bench/optimizer'
    sys.path.insert(0, str(optimizer))
    import containers

    cases = args.case or (list(containers.CASES) if args.full else ['vector'])
    sizes, application = containers.build(args.role, compiler, runtime, args.output, cases)
    histories = []
    for case in cases:
        binary = args.output / args.role / case / 'run'
        success_sizes = (32, 65536) if args.full else (32,)
        for count in success_sizes:
            calls = 2 if count == 65536 else 1
            ok, digest, _ = map(int, subprocess.check_output(
                [binary, str(count), str(calls), '0'], text=True).split())
            assert (ok, digest) == (1, containers.oracle(case, count)), (args.role, case, count)
            histories.append(dict(case=case, items=count, calls=calls, status=ok, digest=digest))
        if compiler:
            count = success_sizes[-1]
            ok, digest, _ = map(int, subprocess.check_output(
                [binary, str(count), '1', '1'], text=True).split())
            assert (ok, digest) == (0, containers.MASK), (args.role, case, count)
            histories.append(dict(case=case, items=count, calls=1, denied=True, status=ok, digest=digest))
    return dict(linked_text_bytes=sizes, application_object_text_bytes=application, histories=histories)


def loop(args, compiler, runtime):
    location = args.view / 'core/bench/optimizer/loop-version'
    sys.path.insert(0, str(location))
    spec = importlib.util.spec_from_file_location('original_loop_driver', location / 'run.py')
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    import check

    frame = args.workload == 'frame'
    source = location / ('owned-prefix.vive' if frame else 'transform.vive')
    if args.comparison == 'eq':
        variant = args.output / source.name
        variant.write_text(check.with_header(source.read_text(), check.EQUALITY))
        source = variant
    build, verify = (check.build_frame, check.verify_frame) if frame else (check.build, check.verify_all)
    directory = args.output / args.role
    if args.frame_control == 'scalar':
        check.CFLAGS.extend(['-fno-vectorize', '-fno-slp-vectorize'])
    elif args.frame_control == 'no-inline':
        check.CFLAGS.append('-fno-inline-functions')
    library = build(directory, args.role, compiler, runtime, source)
    if args.frame_control == 'checked-loop':
        emitted = directory / 'program.c'
        source_text = emitted.read_text()
        # Retain the checked loop and bypass the compiler's disjoint fast path.
        fast, checked = ('b122', 'b14') if args.role == 'before' else ('L68', 'L14')
        patched, changed = re.subn(r'(if \(vive_copy(?:_cells)?\([^\n]+?\)\) goto )' + fast + r';',
                                   r'\g<1>' + checked + ';', source_text)
        if changed != 1:
            raise ValueError('expected one checked-copy successor in the issued frame')
        (directory / 'stock.c').write_text(source_text)
        emitted.write_text(patched)
        obj = check.native(directory, emitted, 'frame.o', runtime)
        library = check.link(directory, [obj, directory / 'runtime.o'], 'vive_transform_frame', 'frame-driver.c', runtime)
    sections = subprocess.check_output(['size', '-A', directory / 'run'], text=True)
    linked = int(re.search(r'^\.text\s+(\d+)', sections, re.MULTILINE)[1])
    result = dict(**driver.shape(directory), linked_executable_text_bytes=linked, checked_histories=verify(library))
    if frame and compiler:
        undefined = subprocess.check_output(['nm', '-u', directory / 'frame.o'], text=True)
        result['frame_object_imports'] = [line.split()[-1] for line in undefined.splitlines()]
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('family', choices=['collections', 'loop-version'])
    parser.add_argument('view', type=Path)
    parser.add_argument('role')
    parser.add_argument('core', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--workload')
    parser.add_argument('--comparison')
    parser.add_argument('--case', action='append')
    parser.add_argument('--frame-control', default='stock')
    parser.add_argument('--full', action='store_true')
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    compiler = None if args.role in ('rust', 'cpp') else args.core / '.lake/build/bin/nativeC'
    run = collections if args.family == 'collections' else loop
    result = run(args, compiler, args.core / 'runtime')
    (args.output / (args.role + '.json')).write_text(json.dumps(result, indent=2) + '\n')


if __name__ == '__main__':
    main()
