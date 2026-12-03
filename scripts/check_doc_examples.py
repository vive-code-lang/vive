"""Run the marked shell examples in Vive's maintained Markdown guides."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from markdown.extensions.fenced_code import FencedBlockPreprocessor

from documentation import ROOT


FENCE = FencedBlockPreprocessor.FENCED_BLOCK_RE
MARKER = re.compile(r'^<!-- vive:run(?: exit=(\d+))? -->[ \t]*$', re.MULTILINE)


def marked_guides():
    matches = subprocess.run(
        ['git', 'grep', '--no-index', '--exclude-standard', '-lz', '-F', '<!-- vive:run', '--', '*.md'],
        cwd=ROOT, stdout=subprocess.PIPE,
    )
    if matches.returncode != 1:
        matches.check_returncode()
    return [ROOT / os.fsdecode(path) for path in matches.stdout.split(b'\0') if path]


def markers(source):
    """Skip fenced quotations of the marker, including in the authoring guide."""
    start = 0
    for fence in FENCE.finditer(source):
        yield from MARKER.finditer(source, start, fence.start())
        start = fence.end()
    yield from MARKER.finditer(source, start)


def comparable(output, language):
    if language == 'json':
        return json.dumps(json.loads(output), sort_keys=True)
    return output


def run_example(source, expected_status, env):
    command = FENCE.match(source)
    if not command or command['lang'] != 'sh':
        raise ValueError('expected a fenced sh block after <!-- vive:run -->')
    expected = FENCE.match(source[command.end():].lstrip())
    result = subprocess.run(
        ['sh', '-ec', command['code']], cwd=ROOT, env=env, text=True,
        stdout=subprocess.PIPE,
    )
    if result.returncode != expected_status:
        raise ValueError(
            f'expected exit status {expected_status}, received {result.returncode}\n{result.stdout}'
        )
    if expected and expected['lang'] in ('json', 'text'):
        language = expected['lang']
        if comparable(result.stdout, language) != comparable(expected['code'], language):
            raise ValueError(f'expected\n{expected["code"]}received\n{result.stdout}')


def check_guide(path):
    source = path.read_text(encoding='utf-8')
    if not MARKER.search(source):
        return 0
    count = 0
    with tempfile.TemporaryDirectory(prefix='vive-example-') as scratch:
        env = {**os.environ, 'TMPDIR': scratch}
        for marker in markers(source):
            line = source.count('\n', 0, marker.start()) + 1
            location = f'{os.path.relpath(path, ROOT)}:{line}'
            try:
                run_example(source[marker.end():].lstrip(), int(marker[1] or 0), env)
            except ValueError as error:
                raise SystemExit(f'{location}: {error}') from error
            count += 1
            print(f'Passed {location}')
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('guides', type=Path, nargs='*', help='Markdown files to exercise')
    args = parser.parse_args()
    guides = args.guides or marked_guides()
    count = sum(check_guide(path) for path in guides)
    if not count:
        raise SystemExit('No marked examples found in the selected guides.')
    print(f'{count} documentation examples passed.')


if __name__ == '__main__':
    main()
